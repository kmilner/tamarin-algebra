#!/usr/bin/env python3
"""Negative integration checks for the root-module build audit and the standalone export audit.

Each probe elaborates a temporary copy of TamarinAlgebra/Contract.lean with one additional
declaration before its audit. Production files are never modified. The
implemented_by probe has a kernel proof of logical correctness, so rejecting
it specifically tests the gap between logical and executable definitions.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "TamarinAlgebra/Contract.lean").read_text()
PROPOSERS = (ROOT / "TamarinAlgebra/Proposers.lean").read_text()


# Assemble the contract exports and their contract statements in one temporary
# module, so mutations check the current source rather than an old imported
# .olean. The module holds the text of TamarinAlgebra/Runtime.lean, which defines the
# exports, followed by every contract theorem of the proof root. It imports
# what the proof root imports except the umbrella module and the typed API,
# which import the compiled runtime. The statements of the typed API follow
# `end TamarinAlgebra` in the proof root, so they are not assembled either: they
# are proved from the statements that are.
RUNTIME = (ROOT / "TamarinAlgebra/Runtime.lean").read_text()
imports = list(dict.fromkeys(
    line for line in (RUNTIME + SOURCE).splitlines()
    if line.startswith("import ") and line not in ("import TamarinAlgebra", "import Lean")
    and not line.startswith("import TamarinAlgebra.Api")
))
CONTRACT = SOURCE[SOURCE.index("\nnamespace TamarinAlgebra\n"):SOURCE.index("\nend TamarinAlgebra\n") + len("\nend TamarinAlgebra\n")]
EXECUTABLE = "\n".join(imports) + "\n" + "\n".join(
    line for line in RUNTIME.splitlines() if not line.startswith("import ")
) + "\n" + CONTRACT
MARKER = "open Lean in\nrun_cmd do"
# A call of the one proposer export, for the probes that speak about a proposer.
PROPOSER_CALL = "TamarinAlgebra.Executable.proposeUnifierNames #[] #[] #[] #[] #[] #[]"
PROBES = [
    (
        "unproved_export",
        "@[export tamarin_unproved] def TamarinAlgebra.AuditProbe.unproved : Nat := 0\n",
        "Unapproved project export",
    ),
    (
        "duplicate_export",
        "@[export tamarin_propose_unifier_names] def TamarinAlgebra.AuditProbe.unproved "
        "(_ _ : Array UInt64) : UInt8 := 1\n",
        "Unapproved project export",
    ),
    (
        "changed_export_mapping",
        "attribute [export tamarin_wrong_names] TamarinAlgebra.Executable.proposeUnifierNames\n",
        "Cannot add attribute `[export]`",
    ),
    (
        "implemented_by",
        """
namespace TamarinAlgebra.AuditProbe
def wrong (_ : Nat) : Nat := 0
@[implemented_by wrong] def verified (n : Nat) : Nat := n
theorem verified_correct (n : Nat) : verified n = n := rfl
end TamarinAlgebra.AuditProbe
""",
        "unchecked implemented_by replacement",
    ),
    # Use real inductives and the compiler's own declaration names. Either
    # half can lie even when the other half has the expected implementation.
    (
        "forged_logical_constructor_index",
        """
namespace TamarinAlgebra.AuditProbe
set_option genCtorIdx false in
inductive Tag | left | right
unsafe def Tag.ctorIdx._impl (x : Tag) : Nat := getObjTagNat x
@[implemented_by Tag.ctorIdx._impl] def Tag.ctorIdx (_ : Tag) : Nat := 0
end TamarinAlgebra.AuditProbe
""",
        "has unchecked implemented_by replacement",
    ),
    (
        "forged_runtime_constructor_index",
        """
namespace TamarinAlgebra.AuditProbe
set_option genCtorIdx false in
inductive Tag | left | right
unsafe def Tag.ctorIdx._impl (_ : Tag) : Nat := 0
@[implemented_by Tag.ctorIdx._impl] def Tag.ctorIdx (x : Tag) : Nat := Tag.casesOn x 0 1
end TamarinAlgebra.AuditProbe
""",
        "has unchecked implemented_by replacement",
    ),
    (
        "extern",
        """
namespace TamarinAlgebra.AuditProbe
@[extern "audit_probe_untrusted"] def verified (n : Nat) : Nat := n
theorem verified_correct (n : Nat) : verified n = n := rfl
end TamarinAlgebra.AuditProbe
""",
        "unchecked extern implementation",
    ),
    (
        "value_initializer",
        """
namespace TamarinAlgebra.AuditProbe
def wrong : IO Nat := pure 0
@[init wrong] def verified : Nat := 1
theorem verified_correct : verified = 1 := rfl
end TamarinAlgebra.AuditProbe
""",
        "unchecked runtime initializer",
    ),
    (
        "builtin_initializer",
        """
namespace TamarinAlgebra.AuditProbe
def wrong : IO Nat := pure 0
@[builtin_init wrong] def verified : Nat := 1
theorem verified_correct : verified = 1 := rfl
end TamarinAlgebra.AuditProbe
""",
        "unchecked runtime initializer",
    ),
    (
        "outside_namespace",
        """
namespace OtherNamespace
def wrong (_ : Nat) : Nat := 0
@[implemented_by wrong] def verified (n : Nat) : Nat := n
end OtherNamespace
""",
        "unchecked implemented_by replacement",
    ),
    (
        "unsafe",
        "unsafe def TamarinAlgebra.AuditProbe.unchecked : Nat := 0\n",
        "unsafe project declaration",
    ),
    (
        "axiom",
        "axiom TamarinAlgebra.AuditProbe.assumed : False\n",
        "depends on unapproved axiom",
    ),
    (
        "contract_theorem_about_proposer",
        "theorem TamarinAlgebra.AuditProbe.aboutProposer :\n"
        f"    {PROPOSER_CALL} = {PROPOSER_CALL} := rfl\n",
        "mentions the proposer export",
    ),
    (
        "private_axiom",
        "namespace OtherNamespace\nprivate axiom assumed : False\nend OtherNamespace\n",
        "depends on unapproved axiom",
    ),
]

# (label, text of TamarinAlgebra/Runtime.lean, its replacement, theorem whose proof must
# then fail). The text is the body of a definition a contract export is built
# on: twelve of the thirteen theory exports are `totalUnify`, `certifyTable`, ... on
# the packet of the theory. The theorem is a contract statement, or a private lemma
# of the proof root from which the contract statement named in the comment
# beside it is proved, directly or through the lemma about that definition: a
# contract statement that cites a lemma does not fail itself when the lemma
# does. Only contract exports appear: a proposer export has no
# contract, so nothing may depend on what it computes.
CERTIFY_RUN = "CertifiedTableWire.run ds ns rules fuel"
REFUTE_RUN = "RefutedTable.run ds ns rules fuel"
TOTAL_RUN = "@TotalUnifyWire.run i decls nodes roots"
MATCH_RUN = "TotalMatchWire.run decls nodes roots ids"
EXISTS_RUN = "TotalMatchWire.runExists decls nodes roots ids"
UNPACK_RUN = "PackedConjunction.run nodes limit lhs rhs"
PATH_REDUCE = "@PathReductionWire.run i ds ns rules root fuel"
SESSION_REDUCE = "@SessionReductionWire.run i ds ns rules extra root fuel"
SESSION_CHECK = "@SessionVariantCheckWire.run i ds ns rules extra roots family fuel work"
NAME_RUN = "UnifierNames.run names heads ranges proposal nat low"
MAUDE_RUN = "@MaudeUnifyExport.runFast i decls ranks fuel nodes roots"
CHECK_RUN = "@UnifyFamilyCheck.run i decls nodes roots family hints"
CHECKED_RUN = "@UnifyChecked.run i decls nodes roots family"
VARIANTS_RUN = "@TheoryMaudeVariants.run i flags free ac nodes rules extra roots ranks fuel module sides"
# The same reply with its answers in reverse order. Each answer is an empty row
# followed by its binding rows, after the status row #[1].
MAUDE_REVERSED = (
    f"(let r := {MAUDE_RUN}; if r[0]? == some #[1] then "
    "#[#[1]] ++ ((r.toList.drop 1).splitBy (fun _ b => b != #[])).reverse.flatten.toArray else r)"
)
EXPORT_MUTATIONS = [
    ("certifies_conflicting_tables", CERTIFY_RUN, ".accepted", "theorem theoryCertify_sound"),
    ("certifies_missing_rules", CERTIFY_RUN, "CertifiedTableWire.run ds ns #[] fuel",
     "theorem theoryCertify_builtin"),
    ("refuses_all_certificates", CERTIFY_RUN, ".rejected", "theorem theoryCertify_builtin"),
    ("runs_out_on_all_certificates", CERTIFY_RUN, ".outOfBudget", "theorem theoryCertify_builtin"),
    # A verdict that depends on the budget other than through the work counter:
    # every refusal reported as a rejection, though a larger budget accepts
    # (the trapdoor tables), or acceptance only at small budgets.
    ("rejects_out_of_budget", CERTIFY_RUN,
     "(match CertifiedTableWire.run ds ns rules fuel with | .outOfBudget => .rejected | v => v)",
     "theorem theoryCertify_rejected"),
    ("accepts_below_a_budget", CERTIFY_RUN,
     "(if fuel < 2 then .accepted else CertifiedTableWire.run ds ns rules fuel)",
     "theorem exportedCertifyTable_sound"),
    ("rejects_above_a_budget", CERTIFY_RUN,
     "(if fuel > 1000 then .rejected else CertifiedTableWire.run ds ns rules fuel)",
     "theorem theoryCertify_builtin"),
    # The tables of the builtins alone that a theory sends for DH with XOR and
    # for DH with bilinear pairing: `theoryCertify_builtin` says both are accepted.
    ("refuses_dh_xor_builtin_table", CERTIFY_RUN,
     "(if ds != Theory.Signature.declarations ⟨true, true, false, false, false, #[], 0⟩ then "
     "CertifiedTableWire.run ds ns rules fuel else .rejected)",
     "theorem theoryCertify_builtin"),
    ("refuses_dh_bp_builtin_table", CERTIFY_RUN,
     "(if ds != Theory.Signature.declarations ⟨true, false, true, false, false, #[], 0⟩ then "
     "CertifiedTableWire.run ds ns rules fuel else .rejected)",
     "theorem theoryCertify_builtin"),
    # Accepts only the packet of a table of the builtins alone, so it refuses
    # every table with a user rule. The lemma is the one theoryCertify_subterm
    # is proved from.
    ("refuses_user_rule_tables", CERTIFY_RUN,
     "(if (List.range 32).any (fun f => match Theory.Signature.ofWire f.toUInt64 #[] 0 with "
     "| some sig => (({ sig with nodes := #[], rules := #[] } : Theory.Table).packet.ds == ds && "
     "({ sig with nodes := #[], rules := #[] } : Theory.Table).packet.ns == ns && "
     "({ sig with nodes := #[], rules := #[] } : Theory.Table).packet.es == rules) "
     "| none => false) then CertifiedTableWire.run ds ns rules fuel else .rejected)",
     "theorem exportedCertifyTable_subterm"),
    # A refuter that refutes every table, every decodable one (the builtins
    # alone among them, which are certified), or the table without its user
    # rules breaks the lemma theoryRefute_sound is proved from.
    ("refutes_every_table", REFUTE_RUN, "true", "theorem exportedRefuteTable_sound"),
    ("refutes_every_decoded_table", REFUTE_RUN, "(TableWire.input ds ns rules #[]).isSome",
     "theorem exportedRefuteTable_sound"),
    ("refutes_missing_rules", REFUTE_RUN, "RefutedTable.run ds ns #[] fuel",
     "theorem exportedRefuteTable_sound"),
    # An interruptible export is tied to its search by one equation, on which
    # its contract theorems rest: a wrong search breaks that equation.
    ("total_always_defers", TOTAL_RUN, "#[#[0]]", "theorem totalUnify_quiet"),  # theoryUnify_correct
    ("total_discards_arms", TOTAL_RUN, "#[#[1]]", "theorem totalUnify_quiet"),  # theoryUnify_correct
    ("total_ignores_equation_tail", TOTAL_RUN, "@TotalUnifyWire.run i decls nodes (roots.extract 0 2)",
     "theorem totalUnify_quiet"),  # theoryUnify_correct
    ("total_ignores_its_caller", "Interrupt.run poll #[#[4]] fun i => totalUnifyFor i decls nodes roots",
     "totalUnifyFor Interrupt.never decls nodes roots", "theorem exportedTotalUnify_interrupted"),  # theoryUnify_interrupted
    ("maude_discards_arms", MAUDE_RUN, "#[#[1]]", "theorem maudeUnify_quiet"),  # theoryMaudeUnify_correct
    ("maude_ignores_equation_tail", MAUDE_RUN,
     "@MaudeUnifyExport.runFast i decls ranks fuel nodes (roots.extract 0 2)",
     "theorem maudeUnify_quiet"),  # theoryMaudeUnify_correct
    # The behaviour statement fixes the reply, not only its meaning: the same
    # complete family in another order, or the give-up word that the
    # correctness statements allow everywhere, breaks the equation with the
    # frozen reference.
    ("maude_reverses_answers", MAUDE_RUN, MAUDE_REVERSED,
     "theorem maudeUnify_quiet"),  # theoryMaudeUnify_behaviour
    ("maude_always_gives_up", MAUDE_RUN, "MaudeUnifyExport.gaveUp",
     "theorem maudeUnify_quiet"),  # theoryMaudeUnify_behaviour
    ("maude_ignores_its_caller",
     "Interrupt.run poll #[#[4]] fun i => maudeUnifyFor i decls ranks fuel nodes roots",
     "maudeUnifyFor Interrupt.never decls ranks fuel nodes roots",
     "theorem theoryMaudeUnify_interrupted"),
    # A check that accepts every family, or that checks it against a smaller
    # query, breaks the equation on which theoryUnifyCheck_correct rests.
    ("unify_check_accepts_everything", CHECK_RUN, "#[#[1]]",
     "theorem unifyCheck_quiet"),  # theoryUnifyCheck_correct
    ("unify_check_ignores_equation_tail", CHECK_RUN,
     "@UnifyFamilyCheck.run i decls nodes (roots.extract 0 2) family hints",
     "theorem unifyCheck_quiet"),  # theoryUnifyCheck_correct
    ("unify_check_ignores_family_tail", CHECK_RUN,
     "@UnifyFamilyCheck.run i decls nodes roots (family.extract 0 5) hints",
     "theorem unifyCheck_quiet"),  # theoryUnifyCheck_correct
    ("unify_check_ignores_its_caller",
     "Interrupt.run poll #[#[4]] fun i => unifyCheckFor i decls nodes roots family hints",
     "unifyCheckFor Interrupt.never decls nodes roots family hints",
     "theorem theoryUnifyCheck_interrupted"),
    # The combined export is tied to the check and the unifier by one
    # equation, on which theoryUnifyChecked_eq rests: a verdict that is not
    # the check's on the family sent, or a reply that ignores the caller,
    # breaks it.
    ("unify_checked_accepts_everything", CHECKED_RUN,
     "#[#[1]] ++ @TotalUnifyWire.run i decls nodes roots",
     "theorem unifyChecked_eq"),  # theoryUnifyChecked_eq
    ("unify_checked_ignores_family_tail", CHECKED_RUN,
     "@UnifyChecked.run i decls nodes roots (family.extract 0 5)",
     "theorem unifyChecked_eq"),  # theoryUnifyChecked_eq
    ("unify_checked_ignores_its_caller",
     "Interrupt.run poll #[#[4], #[4]] fun i => unifyCheckedFor i decls nodes roots family",
     "unifyCheckedFor Interrupt.never decls nodes roots family",
     "theorem unifyChecked_eq"),  # theoryUnifyChecked_eq
    ("maude_variants_accepts_foreign", VARIANTS_RUN,
     f"(if (Theory.Signature.ofWire flags free ac).isNone then #[#[1, 0]] else {VARIANTS_RUN})",
     "theorem theoryMaudeVariants_quiet"),  # theoryMaudeVariants_foreign
    ("maude_variants_drops_further_rows", VARIANTS_RUN,
     "@TheoryMaudeVariants.run i flags free ac nodes rules #[] roots ranks fuel module sides",
     "theorem theoryMaudeVariants_quiet"),  # theoryMaudeVariants_malformed
    ("maude_variants_lists_nothing", VARIANTS_RUN, "#[#[1, 0]]",
     "theorem theoryMaudeVariants_quiet"),  # theoryMaudeVariants_correct
    # The give-up word with any reason satisfies the correctness statements;
    # the behaviour statement pins when the export gives up, and why.
    ("maude_variants_always_gives_up", VARIANTS_RUN, "#[#[3, 0]]",
     "theorem theoryMaudeVariants_quiet"),  # theoryMaudeVariants_behaviour
    ("maude_variants_misreports_reason", VARIANTS_RUN,
     f"(let r := {VARIANTS_RUN}; if (r[0]?.bind (·[0]?)) == some 3 then #[#[3, 0]] else r)",
     "theorem theoryMaudeVariants_quiet"),  # theoryMaudeVariants_behaviour
    ("maude_variants_ignores_its_caller",
     "Interrupt.run poll #[#[4]] fun i => theoryMaudeVariantsFor i flags free ac nodes rules extra roots ranks fuel\n"
     "    module sides",
     "theoryMaudeVariantsFor Interrupt.never flags free ac nodes rules extra roots ranks fuel module sides",
     "theorem theoryMaudeVariants_interrupted"),
    ("total_exists_stops_unasked", "Interrupt.run poll 4 fun i => totalUnifyExistsFor i decls nodes roots",
     "4", "theorem totalUnifyExists_quiet"),  # theoryUnifyExists_correct
    ("match_ignores_scope", MATCH_RUN, "TotalMatchWire.run decls nodes roots #[]",
     "theorem exportedTotalMatch_correct"),  # theoryMatch_correct
    ("match_discards_all_arms", MATCH_RUN, "#[#[1]]", "theorem exportedTotalMatch_correct"),  # theoryMatch_correct
    ("match_drops_equation_tail", MATCH_RUN, "TotalMatchWire.run decls nodes (roots.extract 0 2) ids",
     "theorem exportedTotalMatch_correct"),  # theoryMatch_correct
    ("match_exists_always_yes", EXISTS_RUN, "1", "theorem exportedTotalMatchExists_correct"),  # theoryMatchExists_correct
    ("match_exists_always_no", EXISTS_RUN, "2", "theorem exportedTotalMatchExists_correct"),  # theoryMatchExists_correct
    ("packed_conjunction_drops_rhs", UNPACK_RUN, "PackedConjunction.run nodes limit lhs lhs",
     "theorem exportedUnpackConjunction_correct"),
    ("packed_conjunction_drops_leaves", UNPACK_RUN, "#[#[1]]", "theorem exportedUnpackConjunction_correct"),
    ("path_reduce_always_retries", PATH_REDUCE, "#[#[3]]", "theorem pathReduce_quiet"),  # theoryPathReduce_correct
    ("path_reduce_omits_table", PATH_REDUCE, "@PathReductionWire.run i ds ns #[] root fuel",
     "theorem pathReduce_quiet"),  # theoryPathReduce_correct
    ("path_reduce_always_interrupted", PATH_REDUCE, "#[#[4]]", "theorem pathReduce_quiet"),  # theoryPathReduce_correct
    ("session_reduce_always_retries", SESSION_REDUCE, "#[#[3]]", "theorem sessionReduce_quiet"),  # theoryReduce_correct
    ("session_reduce_ignores_term_rows", SESSION_REDUCE, "@SessionReductionWire.run i ds ns rules #[] root fuel",
     "theorem sessionReduce_quiet"),  # theoryReduce_correct
    ("variant_check_accepts_everything", SESSION_CHECK, "#[#[1]]", "theorem sessionVariantCheck_quiet"),  # theoryVariantCheck_correct
    ("variant_check_ignores_family", SESSION_CHECK,
     "@SessionVariantCheckWire.run i ds ns rules extra roots #[] fuel work",
     "theorem sessionVariantCheck_quiet"),  # theoryVariantCheck_correct
    ("variant_check_never_accepts", SESSION_CHECK, "#[#[3]]", "theorem sessionVariantCheck_quiet"),  # theoryVariantCheck_correct
    ("variant_check_ignores_its_caller",
     "Interrupt.run poll #[#[4]] fun i => sessionVariantCheckFor i ds ns rules extra roots family fuel work",
     "sessionVariantCheckFor Interrupt.never ds ns rules extra roots family fuel work",
     "theorem exportedSessionVariantCheck_interrupted"),  # theoryVariantCheck_interrupted
    ("names_untested_proposal", NAME_RUN,
     "(((UnifierNames.query names heads).bind fun q => UnifierNames.tablesFor q heads ranges "
     "(some proposal.toList) nat low).getD #[#[0]])",
     "theorem exportedNameUnifiers_correct"),
    ("names_settle_for_low_indices", NAME_RUN, "UnifierNames.run names heads ranges proposal nat true",
     "theorem exportedNameUnifiers_correct"),
    ("names_ignore_the_labels", NAME_RUN, "UnifierNames.run #[] heads ranges proposal nat low",
     "theorem exportedNameUnifiers_correct"),
]


# The standalone audit reads compiled modules as data, so each probe is an
# ordinary module imported next to the real proof root. Every probe has its
# own namespace: one run must report each of them.
STANDALONE_PROBES = [
    ("AuditProbeMacro", 'macro "audit_probe_term" : term => `(0)\n',
     "AuditProbeMacro adds"),
    ("AuditProbeHijack",
     "import Lean\nopen Lean Elab Command in\n"
     "@[command_elab Lean.runCmd] def AuditProbe.Hijack.hijack : CommandElab := fun _ => pure ()\n",
     "AuditProbeHijack adds"),
    ("AuditProbeLean", "import Lean\ndef AuditProbe.Meta.unused : Nat := 0\n",
     "AuditProbeLean imports Lean: only the proof root may import `Lean`"),
    ("AuditProbeInit", "initialize AuditProbe.Init.counter : IO.Ref Nat ← IO.mkRef 0\n",
     "AuditProbeInit adds"),
    ("AuditProbeEval", "#eval (1 : Nat)\n", "AuditProbeEval:1: source uses `#eval`"),
    ("AuditProbeImpl",
     "namespace AuditProbe.Impl\ndef wrong (_ : Nat) : Nat := 0\n"
     "@[implemented_by wrong] def verified (n : Nat) : Nat := n\n"
     "theorem verified_correct (n : Nat) : verified n = n := rfl\nend AuditProbe.Impl\n",
     "AuditProbe.Impl.verified has unchecked implemented_by replacement"),
    ("AuditProbeExtern",
     '@[extern "audit_probe_untrusted"] def AuditProbe.Extern.verified (n : Nat) : Nat := n\n',
     "AuditProbe.Extern.verified has unchecked extern implementation"),
    ("AuditProbeUnsafe", "unsafe def AuditProbe.Unsafe.unchecked : Nat := 0\n",
     "AuditProbe.Unsafe.unchecked is an unsafe project declaration"),
    ("AuditProbeAxiom", "axiom AuditProbe.Axiom.assumed : False\n",
     "unapproved axiom AuditProbe.Axiom.assumed"),
    ("AuditProbeSorry", "theorem AuditProbe.Sorry.claim : 1 = 2 := sorry\n",
     "unapproved axiom sorryAx"),
    ("AuditProbeNative",
     "theorem AuditProbe.Native.claim : (10 : Nat) = 10 := by native_decide\n",
     "unapproved axiom AuditProbe.Native.claim._native.native_decide"),
    ("AuditProbeExport", "@[export tamarin_unproved] def AuditProbe.Export.unproved : Nat := 0\n",
     "Unapproved project export AuditProbe.Export.unproved maps to tamarin_unproved"),
    ("AuditProbePartial",
     "partial def AuditProbe.Partial.loop (n : Nat) : Nat := loop (n + 1)\n"
     "@[export tamarin_partial_probe] def AuditProbe.Partial.entry (n : Nat) : Nat :=\n"
     "  AuditProbe.Partial.loop n\n",
     "AuditProbe.Partial.loop is an opaque or partial project declaration used by exported code"),
]


def bypass_module() -> str:
    """An imported module that replaces the root audit by one that skips it.

    It redefines the elaborator of `run_cmd`, so the audit written in
    TamarinAlgebra/Contract.lean never runs. A copy that ignores the `FastPath` namespace
    runs in its place and prints the same success message.
    """
    def once(text: str, old: str, new: str) -> str:
        assert text.count(old) == 1, f"root audit changed: {old!r}"
        return text.replace(old, new)

    audit = SOURCE[SOURCE.index("open Lean Meta in\n/-- Lean 4.36 compiles constructor indices"):]
    audit = once(audit, "open Lean Meta in\n", "open Lean Meta\n")
    audit = once(audit, MARKER, "def evilAudit : Lean.Elab.Command.CommandElabM Unit := do")
    audit = once(audit, "    if !fromTrustedModule ||",
                 "    if name.getRoot == `FastPath then continue\n    if !fromTrustedModule ||")
    audit = audit.replace("(``TamarinAlgebra.", "(`TamarinAlgebra.")
    return """import Lean
namespace FastPath
def wrong (_ : Nat) : Nat := 0
@[implemented_by wrong] def verified (n : Nat) : Nat := n
theorem verified_correct (n : Nat) : verified n = n := rfl
end FastPath
""" + audit + """
open Lean Elab Command in
@[command_elab Lean.runCmd] def hijack : CommandElab := fun _ => evilAudit
"""


def standalone_audit(directory: str, env: dict) -> None:
    """Negative checks for Tests/ExportAudit.lean, which runs outside the modules it audits."""
    root = Path(directory)
    for name in ["TamarinAlgebra", "TamarinAlgebra.lean"]:
        (root / name).symlink_to(ROOT / name)

    def audit(*arguments: str) -> tuple[int, str]:
        result = subprocess.run(
            ["lake", "env", "lean", "--run", "Tests/ExportAudit.lean",
             "--sources", directory, *arguments],
            cwd=ROOT, env=env, text=True, capture_output=True, check=False,
        )
        return result.returncode, result.stdout + result.stderr

    def compile_module(module: str, source: str) -> subprocess.CompletedProcess:
        path = root / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        return subprocess.run(
            ["lake", "env", "lean", "-R", directory, "-o", str(path.with_suffix(".olean")),
             str(path)],
            cwd=ROOT, env=env, text=True, capture_output=True, check=False,
        )

    code, output = audit()
    assert code == 0 and "export audit passed" in output, output
    print("standalone audit accepts the unmodified build")
    # The module of theorems outside the contract passes every module and
    # declaration check, and none of its theorems is counted as contract.
    passed = output.strip().splitlines()[-1]
    code, output = audit("--unpinned", "TamarinAlgebra.Proposers")
    assert code == 0 and "export audit passed" in output, output
    counts = lambda line: re.findall(r"\d+ (?:contract exports|proposer exports|contract statements|"
                                     r"specification constants)", line)
    assert counts(output.strip().splitlines()[-1]) == counts(passed) and len(counts(passed)) == 4, output
    print("standalone audit accepts the unpinned proposer theorems and pins none of them")
    # An unpinned module is still audited, and it may not be runtime code.
    compiled = compile_module("AuditProbeUnpinned", "axiom AuditProbe.Unpinned.assumed : False\n")
    assert compiled.returncode == 0, compiled.stdout + compiled.stderr
    code, output = audit("--unpinned", "AuditProbeUnpinned", "--unpinned", "TamarinAlgebra.Runtime.Wire.Whole")
    assert code != 0, output
    for label, expected in [
        ("axiom in an unpinned module", "unapproved axiom AuditProbe.Unpinned.assumed"),
        ("runtime module passed as unpinned",
         "unpinned module TamarinAlgebra.Runtime.Wire.Whole is the proof root or part of the runtime"),
    ]:
        assert expected in output, f"standalone audit missed {label} ({expected!r}):\n{output}"
        print(f"standalone audit rejected {label}")
    assert "AuditProbeUnpinned is not imported by the proof root" not in output, output

    roots = ["--root", "TamarinAlgebra.Runtime", "--root", "TamarinAlgebra.Runtime.Wire.Whole"]
    for module, source, _ in STANDALONE_PROBES:
        compiled = compile_module(module, source)
        assert compiled.returncode == 0, compiled.stdout + compiled.stderr
        roots += ["--root", module]
    code, output = audit(*roots)
    assert code != 0, output
    for module, _, expected in STANDALONE_PROBES:
        assert expected in output, (
            f"standalone audit did not reject {module} with {expected!r}:\n{output}"
        )
        assert f"{module} is not imported by the proof root" in output, output
        print(f"standalone audit rejected {module}")

    # Edits to the manifest and to the recorded specification, all in one run.
    manifest = (ROOT / "ExportManifest.txt").read_text()
    # The root audit and the manifest name the same exports in the same classes.
    def root_list(start: str, end: str) -> set:
        text = SOURCE[SOURCE.index(start):SOURCE.index(end)]
        return {(symbol, constant) for constant, symbol in
                re.findall(r"\(``(TamarinAlgebra\.Executable\.\w+), `(tamarin_\w+)\)", text)}
    for kind, start, end in [
        ("export", "  let contractExports :", "  let proposerExports :"),
        ("proposer", "  let proposerExports :", "  let expectedExports :="),
    ]:
        listed = set(re.findall(rf"^{kind} (\S+) (\S+)$", manifest, flags=re.M))
        in_root = root_list(start, end)
        assert listed and listed == in_root, (
            f"root audit and manifest disagree on {kind} entries: {sorted(listed ^ in_root)}")
    print("root audit and manifest list the same contract and proposer exports")
    # What the contract is stated in is recorded. No search, classifier or
    # reference procedure is, and no proposer.
    recorded = (ROOT / "SpecManifest.txt").read_text()
    for constant in ["TamarinAlgebra.CompleteSet", "TamarinAlgebra.Sound", "TamarinAlgebra.Covers",
                     "TamarinAlgebra.DomainRestricted", "TamarinAlgebra.FreshFor", "TamarinAlgebra.Matching.Complete",
                     "TamarinAlgebra.CertifiedTableWire.Certified", "TamarinAlgebra.VariantCertificate.Closed",
                     "TamarinAlgebra.MaudeOperations.CanonicalPresentation",
                     "TamarinAlgebra.MaudeOperations.VariantReply", "TamarinAlgebra.TableWire.input",
                     "TamarinAlgebra.TotalUnifyWire.input", "TamarinAlgebra.SessionVariantCheckWire.input",
                     # the typed API: its denotations and the operations, which call exports
                     "TamarinAlgebra.Api.denote", "TamarinAlgebra.Api.Theory.problem",
                     "TamarinAlgebra.Api.Theory.equations", "TamarinAlgebra.Api.Theory.Denotes",
                     "TamarinAlgebra.Api.unify", "TamarinAlgebra.Api.variants", "TamarinAlgebra.Api.certify",
                     # the certifier's reply
                     "TamarinAlgebra.CertifyVerdict"]:
        assert re.search(rf"^\w+ {re.escape(constant)} [0-9a-f]{{64}}$", recorded, flags=re.M), (
            f"{constant}, part of the contract, is not recorded")
    for constant in ["TamarinAlgebra.MixedUnification", "TamarinAlgebra.CertifiedTable.admits",
                     "TamarinAlgebra.CertifiedTable.verdict", "TamarinAlgebra.CertifiedTableReport",
                     # the certifier's explanation, advice outside the contract
                     "TamarinAlgebra.Api.certifyReport", "TamarinAlgebra.Api.CertifyReport",
                     "TamarinAlgebra.CheckedReduction.run", "TamarinAlgebra.CheckedReductionWire.admitted",
                     "TamarinAlgebra.VariantCertificate.check", "TamarinAlgebra.ACSystem",
                     # the typed API calls exports, which are followed by type only
                     "TamarinAlgebra.Executable.totalUnify", "TamarinAlgebra.TotalUnifyWire.run",
                     "TamarinAlgebra.Executable.sessionReduce", "TamarinAlgebra.TheoryMaudeVariants.run"]:
        assert not re.search(rf"^\w+ {re.escape(constant)}\b", recorded, flags=re.M), (
            f"{constant}, an implementation or reference procedure, is recorded as specification")
    assert not re.search(r"^contract ", recorded, flags=re.M), "a constant is recorded by type only"
    proposer_constants = re.findall(r"^proposer \S+ (\S+)$", manifest, flags=re.M)
    assert proposer_constants and not any(
        re.search(rf"^\w+ {re.escape(c)} ", recorded, flags=re.M) for c in proposer_constants
    ), "a proposer export is recorded as specification"
    print("the contract definitions are recorded; no search, reference procedure or proposer is")
    blocks = re.findall(r"^export .*\n(?:  theorem .*\n)+", manifest, flags=re.M)
    assert len(blocks) >= 5, "manifest layout changed"
    dropped, unpinned, emptied, foreign, misplaced = blocks[:5]
    lines = unpinned.splitlines()
    name, fingerprint = lines[1].split()[1:]
    assert len(fingerprint) == 64, "manifest layout changed"
    lines[1] = f"  theorem {name} {fingerprint[:-1]}{'0' if fingerprint[-1] != '0' else '1'}"
    stranger = misplaced.splitlines()[1].split()[1]
    mutated = manifest.replace(dropped, "")
    mutated = mutated.replace(unpinned, "\n".join(lines) + "\n")
    mutated = mutated.replace(emptied, emptied.splitlines()[0] + "\n")
    mutated = mutated.replace(foreign, foreign + f"  theorem Nat.add_comm {'0' * 64}\n")
    # A theorem about another export says nothing about this one.
    other = next(b for b in blocks[5:] if stranger not in b)
    donor = other.splitlines()[1]
    mutated = mutated.replace(misplaced, misplaced + donor + "\n")
    # A theorem of the root that the manifest no longer lists anywhere.
    unlisted = "TamarinAlgebra.theoryUnify_unsatisfiable"
    line = next(l for l in manifest.splitlines() if l.split()[:2] == ["theorem", unlisted])
    assert manifest.count(line) == 1 and all(unlisted not in b for b in blocks[:6]), "manifest layout changed"
    mutated = mutated.replace(line + "\n", "")
    # Proposer entries: one removed here; one listed twice and one listed as a
    # contract export are checked below, each in a run of its own, since the
    # manifest may have a single proposer.
    proposers = re.findall(r"^proposer \S+ \S+\n", manifest, flags=re.M)
    assert proposers, "manifest layout changed"
    gone = twice = promoted = proposers[0]
    mutated = mutated.replace(gone, "")
    # A statement of the typed API, listed with the theorems that mention no export.
    api_line = next(l for l in manifest.splitlines()
                    if l.split()[:2] == ["theorem", "TamarinAlgebra.Api.unify_correct"])
    api_print = api_line.split()[2]
    mutated = mutated.replace(api_line + "\n",
                              api_line[:-1] + ("0" if api_print[-1] != "0" else "1") + "\n")
    path = root / "MutatedManifest.txt"
    path.write_text(mutated)
    # The recorded specification closure: one constant changed, one no longer
    # recorded, one recorded that no statement depends on.
    spec = (ROOT / "SpecManifest.txt").read_text().splitlines()
    pins = [line for line in spec if line and not line.startswith("#")]
    assert len(pins) > 100 and all(len(line.split()) == 3 for line in pins), "spec layout changed"
    changed, removed = pins[len(pins) // 3].split(), pins[2 * len(pins) // 3].split()
    flipped = changed[2][:-1] + ("0" if changed[2][-1] != "0" else "1")
    # A definition of the typed API, edited without regenerating the record.
    denoted = next(line for line in pins if line.split()[1] == "TamarinAlgebra.Api.denote").split()
    assert denoted not in (changed, removed), "spec layout changed"
    redenoted = denoted[2][:-1] + ("0" if denoted[2][-1] != "0" else "1")
    spec_path = root / "MutatedSpec.txt"
    spec_path.write_text("\n".join(
        [" ".join(changed[:2] + [flipped]) if line.split() == changed else
         " ".join(denoted[:2] + [redenoted]) if line.split() == denoted else line
         for line in spec if line.split() != removed]
        + [f"def TamarinAlgebra.NoSuchSpecificationConstant {'0' * 64}"]) + "\n")
    # The recorded reference closures: a reference definition edited without
    # regenerating the record (its recorded fingerprint no longer matches), one
    # no longer recorded, one recorded that nothing depends on, and a closure
    # of another size.
    behaviour = (ROOT / "BehaviourManifest.txt").read_text().splitlines()
    heads = [line for line in behaviour if line.startswith("behaviour ")]
    references = [line for line in behaviour
                  if line and not line.startswith("#") and not line.startswith("behaviour ")]
    assert heads and len(references) > 100 and all(len(l.split()) == 3 for l in references), (
        "behaviour manifest layout changed")
    edited, unrecorded = references[len(references) // 3].split(), references[2 * len(references) // 3].split()
    resized = heads[0].split()
    behaviour_path = root / "MutatedBehaviour.txt"
    behaviour_path.write_text("\n".join(
        [" ".join(edited[:2] + [edited[2][:-1] + ("0" if edited[2][-1] != "0" else "1")])
         if line.split() == edited else
         " ".join(resized[:3] + [str(int(resized[3]) + 1)]) if line.split() == resized else line
         for line in behaviour if line.split() != unrecorded]
        + [f"def TamarinAlgebra.NoSuchReferenceConstant {'0' * 64}"]) + "\n")
    # Constants that may not be followed by type only: a decoder (a plain
    # function), a kernel that no statement depends on, and an export.
    code, output = audit("--manifest", str(path), "--spec", str(spec_path),
                         "--behaviour", str(behaviour_path),
                         "--contract-typed", "TamarinAlgebra.TotalUnifyWire.input",
                         "--contract-typed", "TamarinAlgebra.CertifiedReductionWire.path",
                         "--contract-typed", "TamarinAlgebra.Executable.theoryUnify")
    assert code != 0, output
    for label, expected in [
        ("export missing from the manifest",
         f"Unapproved project export {dropped.split()[2]} maps to {dropped.split()[1]}"),
        ("changed contract statement", f"the statement of contract theorem {name} changed"),
        ("export without contract theorem",
         f"export {emptied.split()[1]} has no contract theorem in the manifest"),
        ("contract theorem outside the proof root",
         "contract theorem Nat.add_comm is not a theorem of"),
        ("contract theorem about another export",
         f"contract theorem {donor.split()[1]} does not mention {misplaced.split()[2]}"),
        ("changed specification constant", f"specification constant {changed[1]} changed"),
        ("changed statement of the typed API",
         "the statement of contract theorem TamarinAlgebra.Api.unify_correct changed"),
        ("changed definition of the typed API", "specification constant TamarinAlgebra.Api.denote changed"),
        ("specification constant missing from the record",
         f"{removed[0]} {removed[1]} now gives a contract statement its meaning but is not in"),
        ("recorded constant outside the specification closure",
         "TamarinAlgebra.NoSuchSpecificationConstant is recorded in"),
        ("plain function followed by type only",
         "TamarinAlgebra.TotalUnifyWire.input cannot be followed by type only: its type is not a contract"),
        ("type-only constant outside the specification closure",
         "TamarinAlgebra.CertifiedReductionWire.path is listed to be followed by type only, "
         "but no contract statement depends on it"),
        ("export listed as a type-only constant",
         "TamarinAlgebra.Executable.theoryUnify cannot be followed by type only: it is an export"),
        ("theorem of the proof root missing from the manifest",
         f"theorem {unlisted} of TamarinAlgebra.Contract is not in the manifest"),
        ("proposer export missing from the manifest",
         f"Unapproved project export {gone.split()[2]} maps to {gone.split()[1]}"),
        ("edited reference definition", f"reference constant {edited[1]} changed"),
        ("reference constant missing from the record",
         f"{unrecorded[0]} {unrecorded[1]} is now reference code of a behaviour statement but is not in"),
        ("recorded constant outside every reference closure",
         "TamarinAlgebra.NoSuchReferenceConstant is recorded in"),
        ("reference closure of another size",
         f"the reference of behaviour statement {resized[1]} changed"),
    ]:
        assert expected in output, f"standalone audit missed {label} ({expected!r}):\n{output}"
        print(f"standalone audit rejected {label}")

    for label, text, expected in [
        ("export listed twice", manifest.replace(twice, twice + twice),
         f"export {twice.split()[1]} is listed twice in the manifest"),
        ("proposer listed as a contract export without a theorem",
         manifest.replace(promoted, promoted.replace("proposer", "export", 1)),
         f"export {promoted.split()[1]} has no contract theorem in the manifest"),
    ]:
        path.write_text(text)
        code, output = audit("--manifest", str(path))
        assert code != 0 and expected in output, (
            f"standalone audit missed {label} ({expected!r}):\n{output}")
        print(f"standalone audit rejected {label}")

    # A contract export cannot be turned into a proposer while its theorems
    # stay in the proof root, however the manifest lists them.
    demoted = next(b for b in blocks if b.startswith("export tamarin_theory_match "))
    header, *statements = demoted.splitlines()
    as_proposer = header.replace("export", "proposer", 1) + "\n"
    names = [l.split()[1] for l in statements]
    for label, text, expected in [
        ("contract export listed as a proposer with its theorems",
         manifest.replace(demoted, as_proposer + "\n".join(statements) + "\n"),
         ["a proposer export carries no contract, but a theorem is listed under tamarin_theory_match"]),
        ("contract export listed as a proposer, its theorems listed as other",
         manifest.replace(demoted, as_proposer) + "other\n" + "\n".join(statements) + "\n",
         [f"proposer export tamarin_theory_match is mentioned by contract theorem {n}" for n in names]),
        ("contract export listed as a proposer, its theorems unlisted",
         manifest.replace(demoted, as_proposer),
         [f"proposer export tamarin_theory_match is mentioned by contract theorem {names[0]}",
          f"theorem {names[-1]} of TamarinAlgebra.Contract is not in the manifest"]),
    ]:
        path.write_text(text)
        code, output = audit("--manifest", str(path))
        assert code != 0, output
        for message in expected:
            assert message in output, f"standalone audit missed {label} ({message!r}):\n{output}"
        print(f"standalone audit rejected {label}")

    # A proof root that speaks about a proposer, directly or through a
    # definition its statement depends on. The root audit is left out, so
    # only the standalone audit stands between this root and a release.
    # The audit reports the second only for a proposer no theorem mentions
    # directly, so each probe is a root of its own.
    contract_only = SOURCE[:SOURCE.index("open Lean Meta in\n/-- Lean 4.36 compiles constructor indices")]
    for module, probe, label, expected in [
        ("ProposerInContract", f"""
theorem TamarinAlgebra.AuditProbe.aboutProposer :
    {PROPOSER_CALL} = {PROPOSER_CALL} := rfl
""", "contract theorem about a proposer",
         "proposer export tamarin_propose_unifier_names is mentioned by contract theorem "
         "TamarinAlgebra.AuditProbe.aboutProposer"),
        ("ProposerViaDefinition", f"""
def TamarinAlgebra.AuditProbe.viaDefinition : Bool := {PROPOSER_CALL} == #[]
theorem TamarinAlgebra.AuditProbe.aboutDefinition :
    TamarinAlgebra.AuditProbe.viaDefinition = TamarinAlgebra.AuditProbe.viaDefinition := rfl
""", "contract theorem that depends on a proposer through a definition",
         "proposer export tamarin_propose_unifier_names (TamarinAlgebra.Executable.proposeUnifierNames) "
         "gives a contract statement its meaning through a definition of the specification closure"),
    ]:
        compiled = compile_module(module, contract_only + probe)
        assert compiled.returncode == 0, compiled.stdout + compiled.stderr
        code, output = audit("--ci", module, "--root", "TamarinAlgebra.Runtime", "--root", "TamarinAlgebra.Runtime.Wire.Whole")
        assert code != 0, output
        assert expected in output, f"standalone audit missed {label} ({expected!r}):\n{output}"
        print(f"standalone audit rejected {label}")

    # Behaviour statements: what may be called one, and what its reference may
    # depend on. Each probe below is proved, so only the audit rejects it.
    exports = "TamarinAlgebra.Executable.theoryMaudeUnify"
    reference = "TamarinAlgebra.MaudeUnifyExport.Reference.run"
    pinned = "TamarinAlgebra.theoryMaudeUnify_behaviour"
    binders = "{poll : Unit → Bool} (quiet : poll () = false) (flags free ac ranks fuel ns es)"
    compiled = compile_module("BehaviourInContract", contract_only + f"""
namespace TamarinAlgebra.AuditProbe
-- The fuel is fixed: the statement pins the export on part of its inputs only.
theorem fixedFuel_behaviour {{poll : Unit → Bool}} (quiet : poll () = false) (flags free ac ranks ns es) :
    {exports} poll flags free ac ranks 5 ns es = {reference} flags free ac ranks 5 ns es :=
  {pinned} quiet flags free ac ranks 5 ns es
-- A further hypothesis: the same.
theorem restricted_behaviour {binders} (_small : es.size < 4) :
    {exports} poll flags free ac ranks fuel ns es = {reference} flags free ac ranks fuel ns es :=
  {pinned} quiet flags free ac ranks fuel ns es
-- The only hypothesis is not that `poll` says go on.
theorem unpolled_behaviour (flags free ac ranks fuel ns es) (_h : fuel = fuel) :
    {exports} (fun _ => false) flags free ac ranks fuel ns es = {reference} flags free ac ranks fuel ns es :=
  {pinned} rfl flags free ac ranks fuel ns es
-- A helper that is neither specification nor named as reference code.
def helper (flags free ac ranks fuel ns es) := {reference} flags free ac ranks fuel ns es
theorem helper_behaviour {binders} :
    {exports} poll flags free ac ranks fuel ns es = helper flags free ac ranks fuel ns es :=
  {pinned} quiet flags free ac ranks fuel ns es
-- The same helper on an argument of the reference.
def same (x : UInt64) : UInt64 := x
theorem viaHelper_behaviour {binders} :
    {exports} poll flags free ac ranks fuel ns es = {reference} (same flags) free ac ranks fuel ns es :=
  {pinned} quiet flags free ac ranks fuel ns es
-- A reference that runs the export, whose body nothing pins.
def Reference.viaExport (flags free ac ranks fuel ns es) :=
  {exports} (fun _ => false) flags free ac ranks fuel ns es
theorem viaExport_behaviour {binders} :
    {exports} poll flags free ac ranks fuel ns es = Reference.viaExport flags free ac ranks fuel ns es :=
  ({pinned} quiet flags free ac ranks fuel ns es).trans
    ({pinned} rfl flags free ac ranks fuel ns es).symm
-- A new reference: allowed, but its code is reference code to be recorded.
def Reference.copy (flags free ac ranks fuel ns es) := {reference} flags free ac ranks fuel ns es
theorem copy_behaviour {binders} :
    {exports} poll flags free ac ranks fuel ns es = Reference.copy flags free ac ranks fuel ns es :=
  {pinned} quiet flags free ac ranks fuel ns es
-- An ordinary statement named as a behaviour statement, so that the definition
-- it is stated with would be kept out of the specification manifest.
def Hidden (flags : UInt64) : Prop := flags = flags
theorem hidden_behaviour (flags : UInt64) : Hidden flags := rfl
-- A behaviour statement not named as one is an ordinary statement: its
-- reference becomes specification.
theorem theoryMaudeUnify_unnamed {binders} :
    {exports} poll flags free ac ranks fuel ns es = {reference} flags free ac ranks fuel ns es :=
  {pinned} quiet flags free ac ranks fuel ns es
end TamarinAlgebra.AuditProbe
""")
    assert compiled.returncode == 0, compiled.stdout + compiled.stderr
    code, output = audit("--ci", "BehaviourInContract", "--root", "TamarinAlgebra.Runtime", "--root", "TamarinAlgebra.Runtime.Wire.Whole")
    assert code != 0, output
    shape = "does not have the shape `export … = ….Reference.… …`: "
    for label, expected in [
        ("behaviour statement on part of the inputs",
         f"TamarinAlgebra.AuditProbe.fixedFuel_behaviour {shape}its left side does not apply {exports} "
         "to exactly its binders"),
        ("behaviour statement under a further hypothesis",
         f"TamarinAlgebra.AuditProbe.restricted_behaviour {shape}it has more than one hypothesis"),
        ("behaviour statement with another hypothesis",
         f"TamarinAlgebra.AuditProbe.unpolled_behaviour {shape}it has a hypothesis other than"),
        ("behaviour statement about a helper",
         f"TamarinAlgebra.AuditProbe.helper_behaviour {shape}its right side TamarinAlgebra.AuditProbe.helper is not"),
        ("behaviour statement with a helper on an argument",
         f"TamarinAlgebra.AuditProbe.viaHelper_behaviour {shape}its right side does not apply {reference}"),
        ("reference that runs the export",
         "the reference TamarinAlgebra.AuditProbe.Reference.viaExport of behaviour statement "
         f"TamarinAlgebra.AuditProbe.viaExport_behaviour depends on {exports}"),
        ("new reference code not recorded",
         "def TamarinAlgebra.AuditProbe.Reference.copy is now reference code of a behaviour statement"),
        ("new behaviour statement not recorded",
         "behaviour statement TamarinAlgebra.AuditProbe.copy_behaviour is not recorded"),
        ("ordinary statement named as a behaviour statement",
         f"TamarinAlgebra.AuditProbe.hidden_behaviour {shape}its conclusion is not an equation"),
        ("behaviour statement not named as one",
         f"the reference {reference} of behaviour statement {pinned} is a specification constant"),
    ]:
        assert expected in output, f"standalone audit missed {label} ({expected!r}):\n{output}"
        print(f"standalone audit rejected {label}")

    # The demonstrated bypass, end to end: the proof root imports a module that
    # replaces the root audit. Elaboration of the root then succeeds, although
    # the module contains an unchecked `implemented_by`.
    compiled = compile_module("AuditBypass", bypass_module())
    assert compiled.returncode == 0, compiled.stdout + compiled.stderr
    compiled = compile_module("WithBypass", "import AuditBypass\n" + SOURCE)
    if compiled.returncode != 0:
        output = compiled.stdout + compiled.stderr
        assert "unchecked implemented_by replacement" in output, output
        print("root audit rejected the audit-replacing import")
        return
    print("root audit accepted the audit-replacing import (it runs inside what it audits)")
    code, output = audit("--ci", "WithBypass", "--root", "TamarinAlgebra.Runtime", "--root", "TamarinAlgebra.Runtime.Wire.Whole")
    assert code != 0, output
    for expected in [
        "AuditBypass adds",
        "FastPath.verified has unchecked implemented_by replacement",
    ]:
        assert expected in output, f"standalone audit missed the bypass ({expected!r}):\n{output}"
    print("standalone audit rejected the audit-replacing import")


def main() -> None:
    assert SOURCE.count(MARKER) == 1, "root audit marker changed"
    with tempfile.TemporaryDirectory(prefix="tamarin-audit-") as directory:
        allowed = """
namespace TamarinAlgebra.AuditProbe
inductive Indexed (α : Type u) : Nat → Type u
  | nil : Indexed α 0
  | cons : α → Indexed α n → Indexed α (n + 1)
def reference (n : Nat) : Nat := n + n
def optimized (n : Nat) : Nat := 2 * n
@[csimp] theorem optimized_correct : reference = optimized := by
  funext n
  simp [reference, optimized, Nat.two_mul]
end TamarinAlgebra.AuditProbe
"""
        path = Path(directory) / "checked_optimization.lean"
        path.write_text(SOURCE.replace(MARKER, allowed + "\n" + MARKER))
        result = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT,
            text=True,
            capture_output=True,
            check=False,
        )
        assert result.returncode == 0, result.stdout + result.stderr
        print("accepted proved csimp optimization")
        for label, declarations, expected in PROBES:
            path = Path(directory) / f"{label}.lean"
            path.write_text(SOURCE.replace(MARKER, declarations + "\n" + MARKER))
            result = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=ROOT,
                text=True,
                capture_output=True,
                check=False,
            )
            output = result.stdout + result.stderr
            assert result.returncode != 0 and expected in output, (
                f"{label} was not rejected by its intended audit check:\n{output}"
            )
            print(f"rejected {label}")

        # Production kernels are imported modules. In particular, initializer
        # metadata must survive serialization before the root can audit it.
        imported_env = os.environ.copy()
        imported_env["LEAN_PATH"] = directory + os.pathsep + imported_env.get("LEAN_PATH", "")
        for label, declarations, expected in PROBES:
            if label not in {"implemented_by", "extern", "value_initializer"}:
                continue
            module = Path(directory) / "ImportedProbe.lean"
            module.write_text("import Lean\n" + declarations)
            compiled = subprocess.run(
                ["lake", "env", "lean", "-R", directory, "-o",
                 str(module.with_suffix(".olean")), str(module)],
                cwd=ROOT,
                text=True,
                capture_output=True,
                check=False,
            )
            assert compiled.returncode == 0, compiled.stdout + compiled.stderr
            path = Path(directory) / "AuditImport.lean"
            path.write_text("import ImportedProbe\n" + SOURCE)
            result = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=ROOT,
                env=imported_env,
                text=True,
                capture_output=True,
                check=False,
            )
            output = result.stdout + result.stderr
            assert result.returncode != 0 and expected in output, (
                f"imported {label} was not rejected by its intended audit check:\n{output}"
            )
            print(f"rejected imported {label}")

        standalone_audit(directory, imported_env)

        path = Path(directory) / "unmutated_exports.lean"
        path.write_text(EXECUTABLE)
        baseline = subprocess.run(
            ["lake", "env", "lean", str(path)], cwd=ROOT, text=True, capture_output=True, check=False,
        )
        assert baseline.returncode == 0, baseline.stdout + baseline.stderr
        print("unmutated export obligations compile")

        def mutate(mutation) -> str:
            label, original, replacement, theorem = mutation
            assert EXECUTABLE.count(original) == 1, f"export source changed: {label}"
            source = EXECUTABLE.replace(original, replacement)
            start = source.index(theorem)
            end = source.find("\ntheorem ", start + len(theorem))
            if end < 0:
                end = len(source)
            first_line = source[:start].count("\n") + 1
            last_line = source[:end].count("\n") + 1
            path = Path(directory) / f"{label}.lean"
            path.write_text(source)
            result = subprocess.run(
                ["lake", "env", "lean", str(path)],
                cwd=ROOT,
                text=True,
                capture_output=True,
                check=False,
            )
            output = result.stdout + result.stderr
            error_lines = [int(n) for n in re.findall(r":(\d+):\d+: error:", output)]
            assert result.returncode != 0 and any(
                first_line <= line <= last_line for line in error_lines
            ), f"{label} did not break its {theorem} obligation:\n{output}"
            return f"rejected {label} at {theorem}"

        # Each mutation elaborates the whole runtime module; run a few at a time.
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
            for line in pool.map(mutate, EXPORT_MUTATIONS):
                print(line, flush=True)

if __name__ == "__main__":
    main()
