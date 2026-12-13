import TamarinAlgebra
import TamarinAlgebra.Theory.ReductionSignatureExtension
import TamarinAlgebra.Wire.CheckedReductionPacket
import TamarinAlgebra.Wire.Fixtures.DHConstructorWireData
import TamarinAlgebra.Wire.Fixtures.DHWireData
import TamarinAlgebra.Rewrite.Tables.TablePresentation
import TamarinAlgebra.Wire.Fixtures.XorConstructorWireData
import TamarinAlgebra.Wire.Fixtures.JointGroupWireData
import TamarinAlgebra.Wire.Fixtures.BilinearWireData
import TamarinAlgebra.Wire.CertifiedReductionWire
import TamarinAlgebra.Wire.VariantCheckWire
import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Wire.VariantDecisionWire
import TamarinAlgebra.Wire.TotalUnifyPacket
import TamarinAlgebra.Unify.Total.TotalUnifyDecline
import TamarinAlgebra.Unify.Answers.UnifierNames
import TamarinAlgebra.Wire.TotalMatchPacket
import TamarinAlgebra.Theory.SignatureExtension
import TamarinAlgebra.Theory.MatchingSignatureExtension
import TamarinAlgebra.Variants.UnavailableSort
import TamarinAlgebra.Variants.VariantSortRestriction
import TamarinAlgebra.Theory.TheoryFacts
import TamarinAlgebra.Theory.TheoryBuiltin
import TamarinAlgebra.Theory.TheoryRules
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsContract
import TamarinAlgebra.Maude.Unify.MaudeUnifyReference
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsReference
import TamarinAlgebra.Api.Facts
import TamarinAlgebra.Api.Identity
import Lean

/-!
# The contract

Every public theorem of this module is a contract statement: the export audit
pins its kernel statement in `ExportManifest.txt` and every definition the
statement depends on in `SpecManifest.txt`. Those definitions are the
specification under `TamarinAlgebra/Spec/`; `TamarinAlgebra/Spec.lean` is the
place to start reading them. Each statement mentions a contract export, one of
the sixteen exports whose reply the Rust backend uses as the answer, or an
operation of the typed API (`TamarinAlgebra/Api.lean`), which calls them, or
states a property of the specification itself.

## Contents

For each operation: the export, its main theorem, then the supporting ones.
Four kinds recur. `_foreign`: arguments that are not those of a valid
signature get the reply to a malformed packet. `_malformed`: so does a query
or table that does not decode. `_interrupted`: the interrupted reply `#[#[4]]`
comes exactly when the caller's `poll` says stop. `_ambient`: the answer stays
correct in every extension of the signature (`Spec/SignatureExtension.lean`).
The other statements of an export say where it may decline or what shape its
reply has.

* Reading the theory of a file (`Spec/Wire/Theory.lean`):
  `theorySignature_decodes`, `theoryQuery_symbols`, `theoryTable_symbols`,
  `theoryTable_rules`, `theoryTable_builtinRules`, `theoryReduceInput_table`,
  `theoryCheckInput_table`.
* Unify, `tamarin_theory_unify`: `theoryUnify_correct`; `theoryUnify_ambient`,
  `theoryUnify_unsatisfiable` (never declines on a query without solutions),
  `theoryUnify_variable_self` (never declines on x = x),
  `_foreign`, `_malformed`, `_interrupted`.
  Existence, `tamarin_theory_unify_exists`: `theoryUnifyExists_correct`;
  `_ambient`, `_foreign`, `_malformed`, `_interrupted`.
  Checking a proposed family, `tamarin_theory_unify_check`:
  `theoryUnifyCheck_correct`; `_foreign`, `_malformed`, `_interrupted`. Both in
  one call, `tamarin_theory_unify_checked`: `theoryUnifyChecked_eq`.
  Unpacking a packed conjunction, `tamarin_unpack_conjunction`:
  `exportedUnpackConjunction_correct`.
* Match, `tamarin_theory_match` and `tamarin_theory_match_exists`:
  `theoryMatch_correct`, `theoryMatchExists_correct`; `_ambient`, `_foreign`
  and `_malformed` of each.
* Certify and refute, `tamarin_theory_certify` and `tamarin_theory_refute`:
  `theoryCertify_sound`, `theoryRefute_sound`; what the certifier must accept,
  `theoryCertify_subterm` and `theoryCertify_builtin` (with
  `theoryTable_builtin`); the budget, `theoryCertify_mono`,
  `theoryCertify_rejected` and `theoryCertify_rejected_mono`;
  `theoryRefute_certified` (never both), `_foreign`, `_malformed`.
* Reduce, `tamarin_theory_reduce`: `theoryReduce_certified`,
  `theoryReduce_complete` (on a certified table); `theoryReduce_correct`,
  `_foreign`, `_malformed`, `_interrupted`. On any table,
  `tamarin_theory_path_reduce`: `theoryPathReduce_correct`; `_foreign`,
  `_malformed`, `_ruleRoot`, `_interrupted`.
* Variants, `tamarin_theory_variant_check`: `theoryVariantCheck_correct`,
  `theoryVariantCheck_certified`; `theoryVariantCheck_decides`,
  `theoryVariantCheck_complete` and `variantDemand_bounded` (where status 3 is
  allowed), `_foreign`, `_malformed`, `_interrupted`.
* Naming, `tamarin_name_unifiers`: `exportedNameUnifiers_correct`;
  `theoryNameUnifiers_total`, `theoryNameUnifiers_natFree`.
* Maude-order exports, whose whole reply is pinned by a behaviour statement:
  `tamarin_theory_maude_unify`: `theoryMaudeUnify_correct`,
  `theoryMaudeUnify_behaviour`; `_foreign`, `_malformed`, `_interrupted`.
  `tamarin_theory_maude_variants`: `theoryMaudeVariants_correct`,
  `theoryMaudeVariants_behaviour`; `_foreign`, `_malformed`, `_interrupted`.
* The Maude backend's unification as one proved generator,
  `tamarin_theory_factored_unify`: `theoryFactoredUnify_correct`; read through
  the naming export, `theoryNameFactoredUnifiers_total`,
  `theoryNameFactoredUnifiers_natFree`; `_foreign`, `_malformed`,
  `_interrupted`.
* Typed API (`TamarinAlgebra/Api.lean`), after `end TamarinAlgebra`:
  `Api.unify_correct`, `Api.unify_empty`, `Api.unify_unsatisfiable`;
  `Api.matchTerms_correct`, `Api.matchTerms_answers`; `Api.certify_sound`,
  `Api.certify_mono`, `Api.certify_rejected`, `Api.certify_rejected_mono`;
  `Api.reduce_correct`, `Api.reduce_complete`; `Api.variants_correct`;
  `Api.variantsCheck_correct`; and `_malformed` of `unify`, `matchTerms`,
  `reduce`, `variants` and `variantsCheck`. The rules: `Api.equations_builtinRules`,
  `Api.equations_stated_canonical`, `Api.rulesAgree_canonical`. The
  signature, the names and equality modulo B: `Api.certify_valid`,
  `Api.sig_symbols`, `Api.sig_injective`, `Api.sig_sorts`, `Api.sig_names`,
  `Api.matchTerms_equivB`, `Api.equalModB_iff`.

The public theorems that do not take the theory of a file
(`exportedUnpackConjunction_correct`, `exportedNameUnifiers_correct`,
`variantDemand_bounded`, and `MaudeOperations.CanonicalPresentation.exists_reply`,
a property of the specification: a reduction reply exists on a canonical
presentation) come first, among the private lemmas they use; the
statements over the theory of a file follow in the order above.

## How the statements are proved

The theory exports but `theoryMaudeVariants` are the definitions `totalUnify`,
`maudeUnify`, `factoredUnify`, `unifyCheck`, `unifyChecked`, `totalUnifyExists`, `totalMatch`,
`totalMatchExists`,
`certifyTable`, `refuteTable`, `pathReduce`, `sessionReduce` and `sessionVariantCheck` on the
packet of the theory. Those
definitions are no exports; the private theorems about them below are lemmas
of the theory statements and not contract. `theoryMaudeVariants` is the search
`TheoryMaudeVariants.run` under the caller's `poll`; its statements below
follow from what `TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsContract` proves of that search.

A correctness statement here says what a reply means in terms of the decoded packet and
the rewrite relation. No such statement names a search, a classifier or a
reference procedure, so declining is limited only where a semantic condition
or a concrete packet does it.

A behaviour statement, a theorem named `…_behaviour`, says instead which
reply an export gives: `export args = ….Reference.… args`, under at most the
hypothesis that `poll` says go on. It pins every reply of the export to a
frozen reference, whose code the standalone audit records in
`BehaviourManifest.txt` apart from the specification. The audit enforces that
shape; see `README.md`. The remaining exports are proposers and carry
no contract. Their theorems, and the coverage statements that were stated
through reference procedures, are in `TamarinAlgebra/Proposers.lean`, which is not
pinned.
-/

namespace TamarinAlgebra

/-! An export that can be interrupted receives the caller's `poll`. When the
first reply is `false` it is the search under the default instance, about
which the library's theorems speak (`Interrupt.run_quiet`). -/

private theorem totalUnify_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.totalUnify poll = TotalUnifyWire.run := by
  funext ds ns es
  exact Interrupt.run_quiet quiet _ _

private theorem maudeUnify_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.maudeUnify poll = MaudeUnifyExport.run := by
  funext ds w fuel ns es
  rw [Executable.maudeUnify, Interrupt.run_quiet quiet, Executable.maudeUnifyFor,
    MaudeUnifyExport.runFast_eq]

private theorem factoredUnify_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.factoredUnify poll = FactoredMaudeUnify.run := by
  funext ds w fuel ns es
  rw [Executable.factoredUnify, Interrupt.run_quiet quiet, Executable.factoredUnifyFor]

private theorem apply_gaveUp (words : Array (Array UInt64)) (nat : Bool) :
    UnifierNames.apply words nat #[#[3]] = none := by
  unfold UnifierNames.apply
  cases UnifierNames.tables words with
  | none => rfl
  | some t => simp [UnifierNames.collect]

private theorem unifyCheck_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.unifyCheck poll = UnifyFamilyCheck.run := by
  funext decls nodes roots family hints
  exact Interrupt.run_quiet quiet _ _

private theorem theoryMaudeVariants_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.theoryMaudeVariants poll = @TheoryMaudeVariants.run Interrupt.never := by
  funext flags free ac nodes rules extra roots ranks fuel module sides
  exact Interrupt.run_quiet quiet _ _

private theorem totalUnifyExists_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.totalUnifyExists poll = TotalUnifyWire.runExists := by
  funext ds ns es
  exact Interrupt.run_quiet quiet _ _

private theorem pathReduce_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.pathReduce poll = PathReductionWire.run := by
  funext ds ns es root n
  exact Interrupt.run_quiet quiet _ _

/-- A written term is not the interrupted reply. -/
private theorem emit_answers {d : TotalUnifyWire.Dictionary} (u : Term d.sig) :
    CheckedReductionWire.emit u ≠ #[#[4]] := by
  unfold CheckedReductionWire.emit
  split <;> simp

private theorem session_answers {d : TotalUnifyWire.Dictionary} (u : Term (TableAmbient.sig d)) :
    SessionWire.emit u ≠ #[#[4]] := by
  unfold SessionWire.emit
  split <;> simp

private theorem sessionReduce_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.sessionReduce poll = SessionReductionWire.run := by
  funext ds ns es extra root n
  exact Interrupt.run_quiet quiet _ _

private theorem sessionVariantCheck_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    Executable.sessionVariantCheck poll = SessionVariantCheckWire.run := by
  funext ds ns es extra roots family fuel work
  exact Interrupt.run_quiet quiet _ _

/-- Every arity-correct query has a complete family on its declared signature,
and the reply is that family fully decoded unless one of its answers uses an
out-of-range identifier and adds more than `2^64 - bound` distinct variables to the query, `bound` being the least
identifier above the variables of the query. Malformed input has the same
decline status. -/
private theorem exportedTotalUnify_correct {poll : Unit → Bool} (quiet : poll () = false) :
    TotalUnifyWire.Packet.Correct (Executable.totalUnify poll) :=
  totalUnify_quiet quiet ▸ TotalUnifyWire.Packet.correct

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
private theorem exportedTotalUnify_interrupted (poll : Unit → Bool) (ds ns es) :
    Executable.totalUnify poll ds ns es = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      cases decoded : TotalUnifyWire.input ds ns es with
      | none =>
        rw [(exportedTotalUnify_correct quiet).malformed _ _ _ decoded] at reply
        cases reply
      | some packet =>
        obtain ⟨d,p⟩ := packet
        obtain ⟨_,_,⟨rows,shape,_⟩ | ⟨declined,_⟩⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
        · rw [reply] at shape
          cases shape
        · rw [declined] at reply
          cases reply
  · exact fun stop => Interrupt.run_stopped stop _ _

/-- The decision export answers 1 exactly when the decoded query has a
unifier, 2 exactly when it has none, and 0 exactly when the packet does not
decode. It never declines a decoded query. -/
private theorem exportedTotalUnifyExists_correct {poll : Unit → Bool} (quiet : poll () = false) :
    TotalUnifyWire.ExistsCorrect (Executable.totalUnifyExists poll) :=
  totalUnifyExists_quiet quiet ▸ TotalUnifyWire.existsCorrect

/-- The interrupted reply 4 is given exactly when the caller's `poll` says
stop. It decides nothing. -/
private theorem exportedTotalUnifyExists_interrupted (poll : Unit → Bool) (ds ns es) :
    Executable.totalUnifyExists poll ds ns es = 4 ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      cases decoded : TotalUnifyWire.input ds ns es with
      | none =>
        rw [(exportedTotalUnifyExists_correct quiet).malformed _ _ _ decoded] at reply
        cases reply
      | some packet =>
        obtain ⟨d,p⟩ := packet
        rcases (exportedTotalUnifyExists_correct quiet).valid _ _ _ _ _ decoded with ⟨yes,_⟩ | ⟨no,_⟩
        · rw [yes] at reply
          cases reply
        · rw [no] at reply
          cases reply
  · exact fun stop => Interrupt.run_stopped stop _ _

/-- The decision also holds in the caller's entire signature, even when only
the declarations occurring in the terms crossed the wire. -/
private theorem exportedTotalUnifyExists_ambient {poll : Unit → Bool} (quiet : poll () = false) {ds ns es d p}
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩) (extra : Signature) :
    Executable.totalUnifyExists poll ds ns es = 1 ↔
      ∃ σ, (SignatureExtension.query extra p).Solves σ := by
  obtain ⟨answers,ok,_⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
  have lifted := (SignatureExtension.correctIn extra p [] ok).mathematical
  have here := ok.mathematical
  have local_iff : (∃ σ, p.Solves σ) ↔ answers ≠ [] := by
    constructor
    · rintro ⟨ρ,sol⟩ empty
      obtain ⟨σ,mem,_⟩ := here.covers ρ sol
      rw [empty] at mem
      cases mem
    · intro some
      obtain ⟨σ,rest,rfl⟩ := List.exists_cons_of_ne_nil some
      exact ⟨σ,here.sound σ List.mem_cons_self⟩
  have ambient_iff : (∃ σ, (SignatureExtension.query extra p).Solves σ) ↔ answers ≠ [] := by
    constructor
    · rintro ⟨ρ,sol⟩ empty
      obtain ⟨σ,mem,_⟩ := lifted.covers ρ sol
      rw [empty] at mem
      cases mem
    · intro some
      obtain ⟨σ,rest,rfl⟩ := List.exists_cons_of_ne_nil some
      exact ⟨_,lifted.sound _ List.mem_cons_self⟩
  rcases (exportedTotalUnifyExists_correct quiet).valid _ _ _ _ _ decoded with ⟨yes,hit⟩ | ⟨no,miss⟩
  · exact ⟨fun _ => ambient_iff.mpr (local_iff.mp hit),fun _ => yes⟩
  · refine ⟨fun yes => by simp [no] at yes,fun hit => ?_⟩
    exact (miss (local_iff.mpr (ambient_iff.mp hit))).elim

theorem exportedUnpackConjunction_correct : PackedConjunction.Correct Executable.unpackConjunction :=
  PackedConjunction.correct

private theorem exportedTotalMatch_correct : TotalMatchWire.Correct Executable.totalMatch :=
  TotalMatchWire.correct

/-- Exact matching coverage in the caller's entire signature, even when
only the declarations occurring in the terms crossed the wire. -/
private theorem exportedTotalMatch_ambient {ds ns es d p} (ids)
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩) :
    ∃ answers, TotalUnifyWire.Packet.Decodes p (Executable.totalMatch ds ns es ids) answers ∧
      ∀ extra : Signature, Matching.Complete (SignatureExtension.query extra p) (TotalMatchWire.Bindable ids)
        (answers.map (SignatureExtension.liftSubst extra)) := by
  obtain ⟨answers,hp,ok⟩ := exportedTotalMatch_correct.valid _ _ _ _ _ _ decoded
  exact ⟨answers,hp,fun extra => SignatureExtension.matching extra p ok⟩

/-- The decision export answers 1 exactly when a scoped match exists and 2
exactly when none exists. -/
private theorem exportedTotalMatchExists_correct : TotalMatchWire.ExistsCorrect Executable.totalMatchExists :=
  TotalMatchWire.existsCorrect

/-- The decision also holds in the caller's entire signature, even when only
the declarations occurring in the terms crossed the wire. -/
private theorem exportedTotalMatchExists_ambient {ds ns es d p} (ids)
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩) (extra : Signature) :
    Executable.totalMatchExists ds ns es ids = 1 ↔
      ∃ σ, Matching.Matches (SignatureExtension.query extra p) σ ∧
        Matching.Scoped (SignatureExtension.query extra p) (TotalMatchWire.Bindable ids) σ := by
  obtain ⟨answers,_,ok⟩ := exportedTotalMatch_correct.valid _ _ _ ids _ _ decoded
  have lifted := (SignatureExtension.matching extra p ok).nonempty_iff
  have here := ok.nonempty_iff
  have same : answers.map (SignatureExtension.liftSubst extra) ≠ [] ↔ answers ≠ [] := by simp
  rcases exportedTotalMatchExists_correct.valid _ _ _ ids _ _ decoded with ⟨yes,hit⟩ | ⟨no,miss⟩
  · exact ⟨fun _ => lifted.mp (same.mpr (here.mpr hit)),fun _ => yes⟩
  · refine ⟨fun yes => by simp [no] at yes,fun hit => ?_⟩
    exact (miss (here.mp (same.mp (lifted.mpr hit)))).elim

/-- What `.accepted` means: the packet decodes and its table is certified,
that is, range restricted, a canonical presentation (terminating and confluent
modulo the declared C and AC laws) and with the finite variant property, over
the dictionary of the packet extended by all ambient names.

`.rejected` and `.outOfBudget` carry no information about the table in
general. `.rejected` is the reply to a malformed packet, and the checker may
also refuse a table that is certified: termination, confluence and the finite
variant property are undecidable, so no statement limits declining on every
table. Declining is limited on the class of `exportedCertifyTable_subterm`, and
`theoryCertify_builtin` limits it on the tables of the builtins alone. Which
other user tables are accepted is guarded by the corpus, not here. What the
budget changes is stated by `theoryCertify_mono`, `theoryCertify_rejected` and
`theoryCertify_rejected_mono`. -/
private theorem exportedCertifyTable_sound {ds ns es fuel}
    (hit : Executable.certifyTable ds ns es fuel = .accepted) :
    ∃ d rs, TableWire.input ds ns es #[] = some ⟨d,rs,[]⟩ ∧ CertifiedTableWire.Certified rs := by
  have spec := CertifiedTableWire.correct ds ns es fuel
  cases decoded : TableWire.input ds ns es #[] with
  | none =>
    rw [decoded] at spec
    exact absurd (hit.symm.trans spec) (by decide)
  | some packet =>
    obtain ⟨d,rs,q⟩ := packet
    exact ⟨d,rs,decoded.symm.trans (TableWire.withoutObservations decoded),
      CertifiedTableWire.sound CertifiedTableWire.correct decoded hit⟩

/-- What `true` of the refuter means: the packet decodes and its table is not
a canonical presentation over the dictionary of the packet extended by all
ambient names, the presentation `exportedCertifyTable_sound` speaks of. Some
term has two irreducible reducts that differ modulo the declared C and AC
laws, so the table is not confluent (`RefutedTable.sound`). `false` carries no
information. -/
private theorem exportedRefuteTable_sound {ds ns es fuel}
    (hit : Executable.refuteTable ds ns es fuel = true) :
    ∃ d rs, TableWire.input ds ns es #[] = some ⟨d,rs,[]⟩ ∧
      ¬ MaudeOperations.CanonicalPresentation (Rewriting.ruleRoot (TableAmbient.liftRules rs)) :=
  RefutedTable.sound hit

/-- The class the certifier has to accept. A decoded table is certified, at
every budget, when it consists of constructor-pattern rules whose results are
subterms or constants (`SubtermTable.Presentation`): every left side is a
free application whose arguments contain no head of a left side; the rules of
one head either all return the subterm at one common position below the root
of their left side, or all return one closed term without a head of a left
side that has fewer symbols than the left side; and every result has the sort
of its left side. These are the equations of pairing, symmetric and
asymmetric encryption and signatures, and user equations of that shape.

Outside this class and the three packets below, refusing stays unlimited:
termination, confluence and the finite variant property are undecidable, so
no certifier accepts every certified table. -/
private theorem exportedCertifyTable_subterm {ds ns es d rs q}
    (decoded : TableWire.input ds ns es #[] = some ⟨d,rs,q⟩)
    (cls : SubtermTable.Presentation rs) (fuel : UInt64) :
    Executable.certifyTable ds ns es fuel = .accepted :=
  CertifiedTableWire.subterm decoded cls fuel

/-- On any decoded table a status 1 reply of the single-path reducer is an
irreducible reduct that keeps the sorts of the input. Convergence of the table
is not assumed, so the reply need not be the only normal form. Status 2 is
returned only for a table that is not range restricted or when an irreducible
reduct lost a sort, and status 3 only while some rewrite path is at least as
long as the depth. -/
private theorem exportedPathReduce_correct {poll : Unit → Bool} (quiet : poll () = false) :
    PathReductionWire.Correct (Executable.pathReduce poll) :=
  pathReduce_quiet quiet ▸ PathReductionWire.correct

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
private theorem exportedPathReduce_interrupted (poll : Unit → Bool) (ds ns es root n) :
    Executable.pathReduce poll ds ns es root n = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [pathReduce_quiet quiet] at reply
      unfold PathReductionWire.run at reply
      repeat' split at reply
      all_goals first
        | exact emit_answers _ reply
        | (simp at reply; done)
  · exact fun stop => Interrupt.run_stopped stop _ _

/-- The session reducer reads the terms of a call from further node rows, over
the table of the rules-only packet and all ambient names. -/
private theorem exportedSessionReduce_correct {poll : Unit → Bool} (quiet : poll () = false) :
    SessionReductionWire.Correct (Executable.sessionReduce poll) :=
  sessionReduce_quiet quiet ▸ SessionReductionWire.correct

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
private theorem exportedSessionReduce_interrupted (poll : Unit → Bool) (ds ns es extra root n) :
    Executable.sessionReduce poll ds ns es extra root n = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [sessionReduce_quiet quiet] at reply
      unfold SessionReductionWire.run at reply
      repeat' split at reply
      all_goals first
        | exact session_answers _ reply
        | (simp at reply; done)
  · exact fun stop => Interrupt.run_stopped stop _ _

/-- Once `certifyTable` accepts the rules-only packet `ds ns es`, every call
that adds node rows to that packet replies with the unique normal form of the
term the rows denote, or with a request for more depth. The certificate is
the one of the rules-only packet. -/
private theorem exportedSessionReduce_certified {poll : Unit → Bool} (quiet : poll () = false)
    {ds ns es extra root n d rs t budget}
    (decoded : SessionReductionWire.input ds ns es extra root = some ⟨d,rs,t⟩)
    (hit : Executable.certifyTable ds ns es budget = .accepted) :
    SessionReductionWire.Answer d rs t (Executable.sessionReduce poll ds ns es extra root n) ∨
      Executable.sessionReduce poll ds ns es extra root n = #[#[3]] :=
  (exportedSessionReduce_correct quiet).valid _ _ _ _ _ _ _ _ _ decoded
    (CertifiedTableWire.sound CertifiedTableWire.correct
      (SessionReductionWire.input_table decoded) hit)

/-- Once `certifyTable` accepts the rules-only packet, every call on that
packet replies with the unique normal form at every depth that bounds all
rewrite paths from its term under the lifted rules. The bound is on the
rewrite relation, so the request for more depth cannot persist. -/
private theorem exportedSessionReduce_complete {poll : Unit → Bool} (quiet : poll () = false)
    {ds ns es extra root d rs t budget}
    (decoded : SessionReductionWire.input ds ns es extra root = some ⟨d,rs,t⟩)
    (hit : Executable.certifyTable ds ns es budget = .accepted) (n : UInt64)
    (within : CheckedReduction.Within (TableAmbient.liftRules rs) n.toNat t) :
    SessionReductionWire.Answer d rs t (Executable.sessionReduce poll ds ns es extra root n) :=
  (exportedSessionReduce_correct quiet).completes _ _ _ _ _ _ _ _ decoded
    (CertifiedTableWire.sound CertifiedTableWire.correct
      (SessionReductionWire.input_table decoded) hit) n within

/-- The session variant checker accepts with status 1 only. -/
private theorem exportedSessionVariantCheck_correct {poll : Unit → Bool} (quiet : poll () = false) :
    SessionVariantCheckWire.Correct (Executable.sessionVariantCheck poll) :=
  sessionVariantCheck_quiet quiet ▸ SessionVariantCheckWire.correct

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It decides nothing about the family. -/
private theorem exportedSessionVariantCheck_interrupted (poll : Unit → Bool)
    (ds ns es extra roots family fuel work) :
    Executable.sessionVariantCheck poll ds ns es extra roots family fuel work = #[#[4]] ↔
      poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      cases decoded : SessionVariantCheckWire.input ds ns es extra roots family with
      | none =>
        rw [(exportedSessionVariantCheck_correct quiet).malformed _ _ _ _ _ _ fuel work decoded] at reply
        cases reply
      | some packet =>
        obtain ⟨d,rs,q,members⟩ := packet
        rcases (exportedSessionVariantCheck_correct quiet).status _ _ _ _ _ _ fuel work _ _ _ _ decoded with
          yes | ⟨reason,index,no⟩ | out
        · rw [yes] at reply
          cases reply
        · rw [no] at reply
          cases reply
        · rw [out] at reply
          cases reply
  · exact fun stop => Interrupt.run_stopped stop _ _

/-- Once `certifyTable` accepts the rules-only packet `ds ns es`, a family
accepted on a call that adds node rows to that packet is a complete set of
variants of the observations the rows denote, with exactly the proposed
substitutions on the variables of the observations. -/
private theorem exportedSessionVariantCheck_certified {poll : Unit → Bool} (quiet : poll () = false)
    {ds ns es extra roots family fuel work d rs q members budget}
    (decoded : SessionVariantCheckWire.input ds ns es extra roots family = some ⟨d,rs,q,members⟩)
    (hit : Executable.certifyTable ds ns es budget = .accepted)
    (accepted : Executable.sessionVariantCheck poll ds ns es extra roots family fuel work = #[#[1]]) :
    ∃ rows, MaudeOperations.VariantReply (Rewriting.ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
      rows.length = members.length ∧
      ∀ pair ∈ members.zip rows, ∀ v, Rewriting.Observed q v →
        pair.2.subst.image v = pair.1.image v := by
  obtain ⟨_,can,_⟩ := CertifiedTableWire.sound CertifiedTableWire.correct
    (SessionVariantCheckWire.input_table decoded) hit
  exact (exportedSessionVariantCheck_correct quiet).accepted _ _ _ _ _ _ _ _ _ _ _ _ decoded accepted can

/-- On a canonical presentation the session variant checker accepts closed
families only, and a rejection names a clause of closedness that fails and
the member that violates it. A reply with status 3 is limited: a term the
check has to normalize has a rewrite path at least as long as the depth, or
the work limit is nonzero and below the number of positions at which the
narrowing layers of the members look for steps (`exhausts`).

The terms a check has to normalize (`VariantCertificate.Demand`) are the
terms of the query, their instances by the members, and the values of the
most general narrowing successors of the members. All of this is stated
through the rewrite relation and subsumption modulo the declared laws: no
unifier, narrower or reducer is named. -/
private theorem exportedSessionVariantCheck_decides {poll : Unit → Bool} (quiet : poll () = false) :
    SessionVariantCheckWire.Decides (Executable.sessionVariantCheck poll) :=
  sessionVariantCheck_quiet quiet ▸ SessionVariantCheckWire.decides

/-- Once `certifyTable` accepts the rules-only packet `ds ns es`, a call
whose depth exceeds every rewrite path from the terms the check has to
normalize, and whose work limit is zero or covers the narrowing layers of the
members, never replies with status 3, and replies with status 1 exactly when
the family is closed. -/
private theorem exportedSessionVariantCheck_complete {poll : Unit → Bool} (quiet : poll () = false)
    {ds ns es extra roots family d rs q members budget}
    (decoded : SessionVariantCheckWire.input ds ns es extra roots family = some ⟨d,rs,q,members⟩)
    (hit : Executable.certifyTable ds ns es budget = .accepted) (fuel work : UInt64)
    (deep : ∀ t, VariantCertificate.Demand (Rewriting.ruleRoot (TableAmbient.liftRules rs)) q members t →
      CheckedReduction.Within (TableAmbient.liftRules rs) fuel.toNat t)
    (funded : work = 0 ∨ ¬VariantCertificate.Overcharged
      (Rewriting.ruleRoot (TableAmbient.liftRules rs)) q members work.toNat) :
    Executable.sessionVariantCheck poll ds ns es extra roots family fuel work ≠ #[#[3]] ∧
      (Executable.sessionVariantCheck poll ds ns es extra roots family fuel work = #[#[1]] ↔
        VariantCertificate.Closed (Rewriting.ruleRoot (TableAmbient.liftRules rs)) q members) := by
  obtain ⟨bound,can,_⟩ := CertifiedTableWire.sound CertifiedTableWire.correct
    (SessionVariantCheckWire.input_table decoded) hit
  have decision := exportedSessionVariantCheck_decides quiet _ _ _ _ _ _ _ _ _ _ decoded
  have open_ : Executable.sessionVariantCheck poll ds ns es extra roots family fuel work ≠ #[#[3]] := by
    intro out
    rcases decision.exhausts fuel work can out with ⟨t,needed,long⟩ | ⟨limited,short⟩
    · exact long (deep t needed)
    · exact funded.elim limited (fun enough => enough short)
  refine ⟨open_,decision.closed fuel work can,fun closed => ?_⟩
  rcases (exportedSessionVariantCheck_correct quiet).status _ _ _ _ _ _ fuel work _ _ _ _ decoded with
    yes | ⟨reason,index,no⟩ | out
  · exact yes
  · exfalso
    obtain ⟨i,_,⟨_,σ,at_i,bad⟩ | ⟨_,bad⟩ | ⟨_,σ,at_i,bad⟩ | ⟨_,bad⟩⟩ :=
      decision.rejects fuel work reason index can no
    · exact bad (closed.normal σ (List.mem_of_getElem? at_i))
    · exact bad closed.start
    · exact bad (closed.step σ (List.mem_of_getElem? at_i))
    · exact bad ⟨bound,(VariantCertificate.nonvar_iff _).mp (VariantCertificate.nonvar_canonical can)⟩
  · exact absurd out open_

/-- The limit on status 3 is not empty: on a range-restricted canonical
presentation one depth bounds every rewrite path from every term a check of
the family has to normalize. -/
theorem variantDemand_bounded {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym]
    [DecidableEq s.ACSym] [DecidableEq s.Atom] {rules : List (Equation s)}
    (bound : ReferenceReduction.Bound rules)
    (canonical : MaudeOperations.CanonicalPresentation (Rewriting.ruleRoot rules)) (q : List (Term s))
    (family : List (Substitution s)) :
    ∃ k : Nat, ∀ t, VariantCertificate.Demand (Rewriting.ruleRoot rules) q family t →
      CheckedReduction.Within rules k t :=
  ⟨_,VariantCertificate.demand_within canonical ((CheckedReduction.rangeBound_iff rules).mpr bound)
    (VariantCertificate.nonvar_canonical canonical) q family⟩

/-- On a canonical presentation every term has a normal form, unique modulo B:
a reduction reply exists for every term, whether or not a reducer computes it. -/
theorem MaudeOperations.CanonicalPresentation.exists_reply {sig : Signature} {R : Rewriting.Root sig}
    (canonical : CanonicalPresentation R) (t : Term sig) : ∃ u, ReductionReply R t u :=
  Rewriting.NormalAlgebra.canonical_reply canonical t

/-- The packet dictionary may contain only the query's symbols. Every reply
other than the decline word still covers caller solutions involving other
symbols. The hypothesis is one the caller observes. -/
private theorem exportedTotalUnify_ambient {poll : Unit → Bool} (quiet : poll () = false) {ds ns es d p}
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩)
    (answered : Executable.totalUnify poll ds ns es ≠ #[#[0]]) :
    ∃ answers, TotalUnifyWire.Packet.Decodes p (Executable.totalUnify poll ds ns es) answers ∧
      ∀ extra : Signature, (Outcome.complete (answers.map (SignatureExtension.liftSubst extra))).CorrectIn
        (SignatureExtension.query extra p) [] := by
  obtain ⟨answers,ok,hp | ⟨declined,_⟩⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
  · exact ⟨answers,hp,fun extra => SignatureExtension.correctIn extra p [] ok⟩
  · exact (answered declined).elim

/-- A decodable query without solutions is never declined: its reply is the
bare status row of the empty family. -/
private theorem exportedTotalUnify_unsatisfiable {poll : Unit → Bool} (quiet : poll () = false) {ds ns es d p}
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩) (unsolvable : ¬ p.Satisfiable) :
    Executable.totalUnify poll ds ns es = #[#[1]] := by
  obtain ⟨answers,ok,reply⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
  have empty : answers = [] := by
    cases answers with
    | nil => rfl
    | cons σ rest => exact (unsolvable ⟨σ,ok.mathematical.sound σ List.mem_cons_self⟩).elim
  subst empty
  rcases reply with hp | ⟨_,σ,hσ,_⟩
  · exact (TotalUnifyWire.Packet.decodes_nil p _).mp hp
  · exact (List.not_mem_nil hσ).elim

/-- The tables of the naming export name the variables that a family of
unifiers adds to its query. A reply of the unifier that decodes to a family
of a query is read through them (`UnifierNames.apply`), and when it can be
read the reading decodes to a family that is the given one, or its members
without a variable of the sort of natural numbers, up to an injective
renaming of the range of each member. Every variable of the range has a
label that no query variable of its sort has. Without a proposal it has the
hint `0` and an index of no query variable, which is above every index of
the query unless the caller settled for less. The export does not see the
reply, and nothing is assumed about what the caller tells it. -/
theorem exportedNameUnifiers_correct : UnifierNames.Correct Executable.nameUnifiers :=
  UnifierNames.correct

/-- The reply of the unifier read through the tables of the naming export is
a complete family of unifiers of the query, with every variable of its range
named apart from the query. The hypothesis is one the caller observes: its
reader succeeded. -/
private theorem exportedNameUnifiers_total {poll : Unit → Bool} (quiet : poll () = false) {ds ns es d p}
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal true low) true
      (Executable.totalUnify poll ds ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (Outcome.complete answers).CorrectIn p [] ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) := by
  obtain ⟨raw,ok,hp | ⟨declined,_⟩⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
  · obtain ⟨answers,packet,labelled,refines,_,fresh,unused,above⟩ :=
      exportedNameUnifiers_correct.valid _ _ _ names heads ranges proposal true low _ _ _ raw named
        decoded hp read
    exact ⟨answers,packet,refines.preserves_correct ok.mathematical,labelled,fresh,unused,above⟩
  · rw [declined,UnifierNames.apply_declined] at read
    cases read

/-- For a module without the sort of natural numbers the reading leaves out
the members with a variable of that sort. It still decides every solution
whose images have no such variable: such a solution solves the query exactly
when it is an instance of a member that is read. -/
private theorem exportedNameUnifiers_natFree {poll : Unit → Bool} (quiet : poll () = false) {ds ns es d p}
    (decoded : TotalUnifyWire.input ds ns es = some ⟨d,p⟩)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal false low) false
      (Executable.totalUnify poll ds ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (∀ σ ∈ answers, DomainRestricted p σ) ∧
      (∀ ρ : Substitution d.sig, (∀ v, p.Occurs v → UnavailableSort.marked .nat (ρ.image v) = false) →
        (p.Solves ρ ↔ ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ)) ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) := by
  obtain ⟨raw,ok,hp | ⟨declined,_⟩⟩ := (exportedTotalUnify_correct quiet).valid _ _ _ _ _ decoded
  · obtain ⟨answers,packet,labelled,refines,_,fresh,unused,above⟩ :=
      exportedNameUnifiers_correct.valid _ _ _ names heads ranges proposal false low _ _ _ raw named
        decoded hp read
    refine ⟨answers,packet,refines.domain,fun ρ clean => ?_,labelled,fresh,unused,above⟩
    rw [UnavailableSort.filterNat_iff p ok.mathematical ρ clean]
    exact refines.equivalent ρ
  · rw [declined,UnifierNames.apply_declined] at read
    cases read


/-! ## Exports over the theory of a Tamarin file

The `tamarin_theory_*` exports take the theory of the file (`Theory.Signature`,
`Theory.Table`) instead of declaration words and add the rules of the enabled
builtins themselves. Each is the definition above on the packet the theory gives
(`Theory.Table.packet`), so every statement below is a lemma above with that
packet, the decoded query or table being read through `Theory`. A call on
a table names the table it runs on by the same arguments `theoryCertify`
receives, so the certificate of a session is the one of its own table. -/

section Theory
open Rewriting MaudeOperations

/-- The declarations of a valid signature decode to exactly its symbols
(`Theory.Signature.symbols`): kinds, ids, arities and sorts. -/
theorem theorySignature_decodes {sig : Theory.Signature} (valid : sig.valid) :
    Whole.declarations sig.declarations.toList = some sig.symbols :=
  Theory.declarations_decode valid

/-- A decoded query is over the symbols of the signature. -/
theorem theoryQuery_symbols {sig : Theory.Signature} {ns es d p}
    (decoded : sig.query ns es = some ⟨d,p⟩) : d.decls = sig.symbols :=
  Theory.query_symbols decoded

/-- A decoded table is over the symbols of its signature. -/
theorem theoryTable_symbols {T : Theory.Table} {d rs q}
    (decoded : T.input = some ⟨d,rs,q⟩) : d.decls = T.symbols :=
  Theory.input_symbols decoded

/-- The table of a reduction call is the table of the theory. -/
theorem theoryReduceInput_table {T : Theory.Table} {extra root d rs t}
    (decoded : T.reduceInput extra root = some ⟨d,rs,t⟩) : T.input = some ⟨d,rs,[]⟩ :=
  Theory.reduceInput_table decoded

/-- The table of a variant check is the table of the theory. -/
theorem theoryCheckInput_table {T : Theory.Table} {extra roots family d rs q members}
    (decoded : T.checkInput extra roots family = some ⟨d,rs,q,members⟩) : T.input = some ⟨d,rs,[]⟩ :=
  Theory.checkInput_table decoded

/-- The rules of a decoded table are the rules of its enabled builtins
(`Theory.Signature.builtinRules`, read as terms over the decoded dictionary by
`Theory.Term.denote`), in order, followed by rules `us`. Without user rules
`us` is empty. When the packet has fewer than `2^64` rows, `us` is what the
table decoder yields for the user's block read by itself, over the same
dictionary. -/
theorem theoryTable_rules {T : Theory.Table} {d rs q} (decoded : T.input = some ⟨d,rs,q⟩) :
    ∃ bs us, T.builtinEquations d = some bs ∧ rs = bs ++ us ∧ (T.rules = #[] → us = []) ∧
      (T.packet.ns.size < UInt64.size →
        TableWire.input T.declarations T.nodes T.rules #[] = some ⟨d,us,[]⟩) :=
  Theory.input_rules decoded

/-- Without user rules a decoded table holds exactly the builtin rules. -/
theorem theoryTable_builtinRules {T : Theory.Table} {d rs q} (decoded : T.input = some ⟨d,rs,q⟩)
    (noRules : T.rules = #[]) : T.builtinEquations d = some rs :=
  Theory.input_builtinRules decoded noRules

/-! ### Unification -/

/-- `exportedTotalUnify_correct` on the query of the signature. -/
theorem theoryUnify_correct {poll : Unit → Bool} (quiet : poll () = false) {sig : Theory.Signature}
    {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) :
    ∃ answers, (Outcome.complete answers).CorrectIn p [] ∧
      (TotalUnifyWire.Packet.Decodes p (Executable.theoryUnify poll sig.flags sig.free sig.ac ns es) answers ∨
        (Executable.theoryUnify poll sig.flags sig.free sig.ac ns es = #[#[0]] ∧
          ∃ σ ∈ answers, TotalUnifyWire.Packet.Overflows p σ)) :=
  (exportedTotalUnify_correct quiet).valid _ _ _ _ _ ((Theory.wire_query sig ns es).trans decoded)

open TotalUnifyWire FreeFactoring in
private theorem variable_self {ds ns es} {d : Dictionary} {v : Variable}
    (decoded : input ds ns es = some ⟨d,[⟨.var v,.var v⟩]⟩) :
    run ds ns es ≠ #[#[0]] := by
  let p : Problem d.sig := [⟨.var v,.var v⟩]
  have fit : v.id < UInt64.size := (input_fieldsFit decoded _ List.mem_cons_self).1
  have quick : p.any NarrowingClash.quick = false := by
    simp [p, NarrowingClash.quick, NarrowingClash.heads, NarrowingClash.shallow,
      NarrowingClash.rootPossible, Subsort.check]
  have factored : (factor p).todo = [] ∧ (factor p).kept = [] ∧ (factor p).θ = .identity := by
    simp [factor, p, fuel, weight, spread, FreeFactoring.split, restart, go]
  obtain ⟨σ, same, img⟩ := TotalUnifyFast.family_solved p (by rfl) quick factored.1 factored.2.1
  intro declined
  have failed : pack p (family p) = none := (Packet.declined_iff_pack_none decoded).mp declined
  rw [same, factored.2.2] at failed
  have fits : Packet.Representable p [σ.compose .identity] := by
    intro τ hτ w hw
    obtain rfl := List.mem_singleton.mp hτ
    have eq : w = v := by simpa [p, Problem.variables, Term.variables] using hw
    subst w
    exact ⟨fit, show Packet.FieldsFit (σ.image v) from by rw [img]; exact fit⟩
  obtain ⟨wire, packed⟩ := Packet.pack_exists _ _ fits
  rw [packed] at failed
  cases failed

/-- A single equation x = x needs no fresh identifier. Even at the largest
word-sized identifier, a decoded query of this form must receive an answer. -/
theorem theoryUnify_variable_self {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d v}
    (decoded : sig.query ns es = some ⟨d,[⟨.var v,.var v⟩]⟩) :
    Executable.theoryUnify poll sig.flags sig.free sig.ac ns es ≠ #[#[0]] := by
  rw [Executable.theoryUnify, totalUnify_quiet quiet]
  exact variable_self ((Theory.wire_query sig ns es).trans decoded)

theorem theoryUnify_ambient {poll : Unit → Bool} (quiet : poll () = false) {sig : Theory.Signature}
    {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩)
    (answered : Executable.theoryUnify poll sig.flags sig.free sig.ac ns es ≠ #[#[0]]) :
    ∃ answers, TotalUnifyWire.Packet.Decodes p (Executable.theoryUnify poll sig.flags sig.free sig.ac ns es)
        answers ∧
      ∀ extra : Signature, (Outcome.complete (answers.map (SignatureExtension.liftSubst extra))).CorrectIn
        (SignatureExtension.query extra p) [] :=
  exportedTotalUnify_ambient quiet ((Theory.wire_query sig ns es).trans decoded) answered

theorem theoryUnify_unsatisfiable {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩)
    (unsolvable : ¬ p.Satisfiable) :
    Executable.theoryUnify poll sig.flags sig.free sig.ac ns es = #[#[1]] :=
  exportedTotalUnify_unsatisfiable quiet ((Theory.wire_query sig ns es).trans decoded) unsolvable

/-- Arguments that are not those of a valid signature get the reply to a
malformed packet. -/
theorem theoryUnify_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (ns es) :
    Executable.theoryUnify poll flags free ac ns es = #[#[0]] :=
  (exportedTotalUnify_correct quiet).malformed _ _ _ (Theory.wire_query_none foreign ns es)

theorem theoryUnify_malformed {poll : Unit → Bool} (quiet : poll () = false) {sig : Theory.Signature}
    {ns es} (malformed : sig.query ns es = none) :
    Executable.theoryUnify poll sig.flags sig.free sig.ac ns es = #[#[0]] :=
  (exportedTotalUnify_correct quiet).malformed _ _ _ ((Theory.wire_query sig ns es).trans malformed)

theorem theoryUnify_interrupted (poll : Unit → Bool) (flags free ac ns es) :
    Executable.theoryUnify poll flags free ac ns es = #[#[4]] ↔ poll () = true :=
  exportedTotalUnify_interrupted poll _ ns es

/-! ### Naming the variables of an answer -/

theorem theoryNameUnifiers_total {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal true low) true
      (Executable.theoryUnify poll sig.flags sig.free sig.ac ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (Outcome.complete answers).CorrectIn p [] ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) :=
  exportedNameUnifiers_total quiet ((Theory.wire_query sig ns es).trans decoded) names heads ranges
    proposal low read

theorem theoryNameUnifiers_natFree {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal false low) false
      (Executable.theoryUnify poll sig.flags sig.free sig.ac ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (∀ σ ∈ answers, DomainRestricted p σ) ∧
      (∀ ρ : Substitution d.sig, (∀ v, p.Occurs v → UnavailableSort.marked .nat (ρ.image v) = false) →
        (p.Solves ρ ↔ ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ)) ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) :=
  exportedNameUnifiers_natFree quiet ((Theory.wire_query sig ns es).trans decoded) names heads ranges
    proposal low read

/-! ### Whether a unifier exists -/

theorem theoryUnifyExists_correct {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) :
    (Executable.theoryUnifyExists poll sig.flags sig.free sig.ac ns es = 1 ∧ ∃ σ, p.Solves σ) ∨
      (Executable.theoryUnifyExists poll sig.flags sig.free sig.ac ns es = 2 ∧ ¬ ∃ σ, p.Solves σ) :=
  (exportedTotalUnifyExists_correct quiet).valid _ _ _ _ _ ((Theory.wire_query sig ns es).trans decoded)

theorem theoryUnifyExists_ambient {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (extra : Signature) :
    Executable.theoryUnifyExists poll sig.flags sig.free sig.ac ns es = 1 ↔
      ∃ σ, (SignatureExtension.query extra p).Solves σ :=
  exportedTotalUnifyExists_ambient quiet ((Theory.wire_query sig ns es).trans decoded) extra

theorem theoryUnifyExists_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (ns es) :
    Executable.theoryUnifyExists poll flags free ac ns es = 0 :=
  (exportedTotalUnifyExists_correct quiet).malformed _ _ _ (Theory.wire_query_none foreign ns es)

theorem theoryUnifyExists_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es} (malformed : sig.query ns es = none) :
    Executable.theoryUnifyExists poll sig.flags sig.free sig.ac ns es = 0 :=
  (exportedTotalUnifyExists_correct quiet).malformed _ _ _ ((Theory.wire_query sig ns es).trans malformed)

theorem theoryUnifyExists_interrupted (poll : Unit → Bool) (flags free ac ns es) :
    Executable.theoryUnifyExists poll flags free ac ns es = 4 ↔ poll () = true :=
  exportedTotalUnifyExists_interrupted poll _ ns es

/-! ### Maude's unification

`theoryMaudeUnify` takes the query of `theoryUnify` and, besides, rank words
and fuel, which steer the port of Maude's unification algorithm and change
nothing below: the statements hold for every value of them. Its reply is the
give-up word `#[#[3]]`, or the status row `#[1]` followed, for each member of
a complete family of unifiers in the sense of `theoryUnify_correct`, by one
binding row for each variable of the query, in an order of those variables
that all members share. -/

/-- Whatever the ranks and the fuel, a decoded query gets the give-up word or
a complete family of unifiers, with the notion of `theoryUnify_correct`, each
member written as one row per variable of the query in the order `vs`. -/
theorem theoryMaudeUnify_correct {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (ranks fuel) :
    Executable.theoryMaudeUnify poll sig.flags sig.free sig.ac ranks fuel ns es = #[#[3]] ∨
      ∃ answers vs rows, (Outcome.complete answers).CorrectIn p [] ∧ vs.Nodup ∧
        (∀ v, v ∈ vs ↔ p.Occurs v) ∧
        (Executable.theoryMaudeUnify poll sig.flags sig.free sig.ac ranks fuel ns es).toList =
          #[1] :: rows ∧
        TotalUnifyWire.Packet.Payload d vs rows answers := by
  rw [Executable.theoryMaudeUnify, maudeUnify_quiet quiet]
  exact MaudeUnifyExport.run_valid ((Theory.wire_query sig ns es).trans decoded) ranks fuel

/-- Which family, in which order, with which names, and when the give-up word:
when the caller's `poll` says go on, the reply is exactly that of the frozen
reference, the port of Maude's unification algorithm as it was when this was
pinned (`TamarinAlgebra.Maude.Unify.MaudeUnifyReference`, recorded in `BehaviourManifest.txt`). -/
theorem theoryMaudeUnify_behaviour {poll : Unit → Bool} (quiet : poll () = false)
    (flags free ac ranks fuel ns es) :
    Executable.theoryMaudeUnify poll flags free ac ranks fuel ns es =
      MaudeUnifyExport.Reference.run flags free ac ranks fuel ns es := by
  rw [Executable.theoryMaudeUnify, maudeUnify_quiet quiet]
  rfl

/-- Arguments that are not those of a valid signature get the reply to a
malformed packet. -/
theorem theoryMaudeUnify_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (ranks fuel ns es) :
    Executable.theoryMaudeUnify poll flags free ac ranks fuel ns es = #[#[0]] := by
  rw [Executable.theoryMaudeUnify, maudeUnify_quiet quiet]
  exact MaudeUnifyExport.run_malformed (Theory.wire_query_none foreign ns es) ranks fuel

theorem theoryMaudeUnify_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es} (malformed : sig.query ns es = none) (ranks fuel) :
    Executable.theoryMaudeUnify poll sig.flags sig.free sig.ac ranks fuel ns es = #[#[0]] := by
  rw [Executable.theoryMaudeUnify, maudeUnify_quiet quiet]
  exact MaudeUnifyExport.run_malformed ((Theory.wire_query sig ns es).trans malformed) ranks fuel

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
theorem theoryMaudeUnify_interrupted (poll : Unit → Bool) (flags free ac ranks fuel ns es) :
    Executable.theoryMaudeUnify poll flags free ac ranks fuel ns es = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [Executable.theoryMaudeUnify, maudeUnify_quiet quiet] at reply
      cases decoded : TotalUnifyWire.input (Theory.wireDeclarations flags free ac) ns es with
      | none =>
        rw [MaudeUnifyExport.run_malformed decoded] at reply
        cases reply
      | some packet =>
        obtain ⟨d,p⟩ := packet
        rcases MaudeUnifyExport.run_valid decoded ranks fuel with gave | ⟨_,_,rows,_,_,_,shape,_⟩
        · rw [gave] at reply
          cases reply
        · rw [reply] at shape
          cases shape
  · intro stop
    rw [Executable.theoryMaudeUnify, Executable.maudeUnify]
    exact Interrupt.run_stopped stop _ _

/-! ### The Maude backend's unification as one proved generator

`theoryFactoredUnify` takes the query of `theoryUnify` and, besides, rank
words and fuel. It runs the Maude backend's free unifier on the query and the
port of Maude's unification algorithm on the equations that free unifier
leaves, and composes the port's answers with the free unifier's bindings. The
rank words and the fuel steer which family is listed and in which order, and
change nothing below: the statements hold for every value of them. The reply
is the give-up word `#[#[3]]`, or a reply of the shape of `theoryUnify`'s,
which the naming export reads as it reads that one. Nothing here says that the
family, its order or its names are those of the Maude backend; that is checked
on the corpus, not proved. -/

/-- Whatever the ranks and the fuel, a decoded query gets the give-up word or
a reply that lists a complete family of unifiers, with the notion of
`theoryUnify_correct`, in the form of a reply of `theoryUnify`. -/
theorem theoryFactoredUnify_correct {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (ranks fuel) :
    Executable.theoryFactoredUnify poll sig.flags sig.free sig.ac ranks fuel ns es = #[#[3]] ∨
      ∃ answers, (Outcome.complete answers).CorrectIn p [] ∧
        TotalUnifyWire.Packet.Decodes p
          (Executable.theoryFactoredUnify poll sig.flags sig.free sig.ac ranks fuel ns es) answers := by
  rw [Executable.theoryFactoredUnify, factoredUnify_quiet quiet]
  exact FactoredMaudeUnify.run_valid ((Theory.wire_query sig ns es).trans decoded) ranks fuel

/-- The reply read through the tables of the naming export, as
`theoryNameUnifiers_total` reads a reply of `theoryUnify`. -/
theorem theoryNameFactoredUnifiers_total {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (ranks fuel)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal true low) true
      (Executable.theoryFactoredUnify poll sig.flags sig.free sig.ac ranks fuel ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (Outcome.complete answers).CorrectIn p [] ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) := by
  have input := (Theory.wire_query sig ns es).trans decoded
  rcases theoryFactoredUnify_correct quiet decoded ranks fuel with gave | ⟨raw,ok,hp⟩
  · rw [gave, apply_gaveUp] at read
    cases read
  · obtain ⟨answers,packet,labelled,refines,_,fresh,unused,above⟩ :=
      exportedNameUnifiers_correct.valid _ _ _ names heads ranges proposal true low _ _ _ raw named
        input hp read
    exact ⟨answers,packet,refines.preserves_correct ok.mathematical,labelled,fresh,unused,above⟩

/-- `theoryNameFactoredUnifiers_total` for a module without the sort of natural
numbers, as `theoryNameUnifiers_natFree` says it of a reply of `theoryUnify`. -/
theorem theoryNameFactoredUnifiers_natFree {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (ranks fuel)
    (names heads : Array UInt64) (ranges proposal : Array (Array UInt64)) (low : Bool) {named}
    (read : UnifierNames.apply (Executable.nameUnifiers names heads ranges proposal false low) false
      (Executable.theoryFactoredUnify poll sig.flags sig.free sig.ac ranks fuel ns es) = some named) :
    ∃ answers, UnifierNames.Decodes p named answers ∧
      (∀ σ ∈ answers, DomainRestricted p σ) ∧
      (∀ ρ : Substitution d.sig, (∀ v, p.Occurs v → UnavailableSort.marked .nat (ρ.image v) = false) →
        (p.Solves ρ ↔ ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ)) ∧
      (answers ≠ [] → UnifierNames.Labelled names p) ∧
      (∀ σ ∈ answers, UnifierNames.Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, UnifierNames.Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, UnifierNames.Above names p σ) := by
  have input := (Theory.wire_query sig ns es).trans decoded
  rcases theoryFactoredUnify_correct quiet decoded ranks fuel with gave | ⟨raw,ok,hp⟩
  · rw [gave, apply_gaveUp] at read
    cases read
  · obtain ⟨answers,packet,labelled,refines,_,fresh,unused,above⟩ :=
      exportedNameUnifiers_correct.valid _ _ _ names heads ranges proposal false low _ _ _ raw named
        input hp read
    refine ⟨answers,packet,refines.domain,fun ρ clean => ?_,labelled,fresh,unused,above⟩
    rw [UnavailableSort.filterNat_iff p ok.mathematical ρ clean]
    exact refines.equivalent ρ

/-- Arguments that are not those of a valid signature get the reply to a
malformed packet. -/
theorem theoryFactoredUnify_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (ranks fuel ns es) :
    Executable.theoryFactoredUnify poll flags free ac ranks fuel ns es = #[#[0]] := by
  rw [Executable.theoryFactoredUnify, factoredUnify_quiet quiet]
  exact FactoredMaudeUnify.run_malformed (Theory.wire_query_none foreign ns es) ranks fuel

theorem theoryFactoredUnify_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es} (malformed : sig.query ns es = none) (ranks fuel) :
    Executable.theoryFactoredUnify poll sig.flags sig.free sig.ac ranks fuel ns es = #[#[0]] := by
  rw [Executable.theoryFactoredUnify, factoredUnify_quiet quiet]
  exact FactoredMaudeUnify.run_malformed ((Theory.wire_query sig ns es).trans malformed) ranks fuel

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
theorem theoryFactoredUnify_interrupted (poll : Unit → Bool) (flags free ac ranks fuel ns es) :
    Executable.theoryFactoredUnify poll flags free ac ranks fuel ns es = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [Executable.theoryFactoredUnify, factoredUnify_quiet quiet] at reply
      cases decoded : TotalUnifyWire.input (Theory.wireDeclarations flags free ac) ns es with
      | none =>
        rw [FactoredMaudeUnify.run_malformed decoded] at reply
        cases reply
      | some packet =>
        obtain ⟨d,p⟩ := packet
        rcases FactoredMaudeUnify.run_valid decoded ranks fuel with gave | ⟨_,_,rows,shape,_⟩
        · rw [gave] at reply
          cases reply
        · rw [reply] at shape
          cases shape
  · intro stop
    rw [Executable.theoryFactoredUnify, Executable.factoredUnify]
    exact Interrupt.run_stopped stop _ _

/-! ### Checking a proposed family of unifiers

`theoryUnifyCheck` takes the query of `theoryUnify`, a family of substitutions
proposed by the caller, written as the rows of a reply of `theoryMaudeUnify`
after its status row (for each member an empty row, then one binding row per
variable of the query, in one order of those variables that all members
share), and hints, which order the search and change nothing below: the
statements hold for every value of them. An accepted family is a complete
family of unifiers in the sense of `theoryUnify_correct`. -/

/-- On a decoded query the reply is `#[#[0]]`, `#[#[1]]`, a refusal
`#[#[2, reason, index]]` or the give-up word `#[#[3]]`. Whatever the hints,
the reply `#[#[1]]` means that the rows of the family decode, in an order `vs`
of the query's variables, to a complete family of unifiers, with the notion of
`theoryUnify_correct`: the conclusion of `theoryMaudeUnify_correct` for the
rows of its own reply. -/
theorem theoryUnifyCheck_correct {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es d p} (decoded : sig.query ns es = some ⟨d,p⟩) (family hints) :
    (Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[0]] ∨
      Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[1]] ∨
      (∃ reason index,
        Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[2,reason,index]]) ∨
      Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[3]]) ∧
    (Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[1]] →
      ∃ answers vs, vs.Nodup ∧ (∀ v, v ∈ vs ↔ p.Occurs v) ∧
        TotalUnifyWire.Packet.Payload d vs family.toList answers ∧
        (Outcome.complete answers).CorrectIn p []) := by
  rw [Executable.theoryUnifyCheck, unifyCheck_quiet quiet]
  have input := (Theory.wire_query sig ns es).trans decoded
  refine ⟨?_, UnifyFamilyCheck.run_accepted input⟩
  rcases UnifyFamilyCheck.run_status (Theory.wireDeclarations sig.flags sig.free sig.ac) ns es family hints
    with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- Arguments that are not those of a valid signature get the reply to a
malformed packet. -/
theorem theoryUnifyCheck_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (ns es family hints) :
    Executable.theoryUnifyCheck poll flags free ac ns es family hints = #[#[0]] := by
  rw [Executable.theoryUnifyCheck, unifyCheck_quiet quiet]
  exact UnifyFamilyCheck.run_malformed (Theory.wire_query_none foreign ns es) family hints

theorem theoryUnifyCheck_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {sig : Theory.Signature} {ns es} (malformed : sig.query ns es = none) (family hints) :
    Executable.theoryUnifyCheck poll sig.flags sig.free sig.ac ns es family hints = #[#[0]] := by
  rw [Executable.theoryUnifyCheck, unifyCheck_quiet quiet]
  exact UnifyFamilyCheck.run_malformed ((Theory.wire_query sig ns es).trans malformed) family hints

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. It carries no answer. -/
theorem theoryUnifyCheck_interrupted (poll : Unit → Bool) (flags free ac ns es family hints) :
    Executable.theoryUnifyCheck poll flags free ac ns es family hints = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [Executable.theoryUnifyCheck, unifyCheck_quiet quiet] at reply
      rcases UnifyFamilyCheck.run_status (Theory.wireDeclarations flags free ac) ns es family hints
        with h | h | ⟨_, _, h⟩ <;> rw [h] at reply <;> cases reply
  · intro stop
    rw [Executable.theoryUnifyCheck, Executable.unifyCheck]
    exact Interrupt.run_stopped stop _ _

/-! ### The total unifier and the check in one call

`theoryUnifyChecked` replies the reply of `theoryUnifyCheck` on the family,
which is one row, followed by the reply of `theoryUnify`, from one run of the
total unifier. It orders the check's search by hints of its own; the
statements of `theoryUnifyCheck` hold for every value of them. -/

private theorem unifyChecked_eq (poll : Unit → Bool) (decls nodes roots family) :
    Executable.unifyChecked poll decls nodes roots family =
      Executable.unifyCheck poll decls nodes roots family #[] ++
        Executable.totalUnify poll decls nodes roots := by
  rw [Executable.unifyChecked, Executable.unifyCheck, Executable.totalUnify]
  cases quiet : poll () with
  | false =>
    rw [Interrupt.run_quiet quiet, Interrupt.run_quiet quiet, Interrupt.run_quiet quiet]
    exact UnifyChecked.run_eq _ _ _ _
  | true =>
    rw [Interrupt.run_stopped quiet, Interrupt.run_stopped quiet, Interrupt.run_stopped quiet]
    rfl

theorem theoryUnifyChecked_eq (poll : Unit → Bool) (flags free ac ns es family) :
    Executable.theoryUnifyChecked poll flags free ac ns es family =
      Executable.theoryUnifyCheck poll flags free ac ns es family #[] ++
        Executable.theoryUnify poll flags free ac ns es :=
  unifyChecked_eq _ _ _ _ _

/-! ### Matching -/

theorem theoryMatch_correct {sig : Theory.Signature} {ns es d p} (ids)
    (decoded : sig.query ns es = some ⟨d,p⟩) :
    ∃ answers, TotalUnifyWire.Packet.Decodes p (Executable.theoryMatch sig.flags sig.free sig.ac ns es ids)
        answers ∧ Matching.Complete p (TotalMatchWire.Bindable ids) answers :=
  exportedTotalMatch_correct.valid _ _ _ ids _ _ ((Theory.wire_query sig ns es).trans decoded)

theorem theoryMatch_ambient {sig : Theory.Signature} {ns es d p} (ids)
    (decoded : sig.query ns es = some ⟨d,p⟩) :
    ∃ answers, TotalUnifyWire.Packet.Decodes p (Executable.theoryMatch sig.flags sig.free sig.ac ns es ids)
        answers ∧
      ∀ extra : Signature, Matching.Complete (SignatureExtension.query extra p) (TotalMatchWire.Bindable ids)
        (answers.map (SignatureExtension.liftSubst extra)) :=
  exportedTotalMatch_ambient ids ((Theory.wire_query sig ns es).trans decoded)

theorem theoryMatch_foreign {flags free ac} (foreign : Theory.Signature.ofWire flags free ac = none)
    (ns es ids) : Executable.theoryMatch flags free ac ns es ids = #[#[0]] :=
  exportedTotalMatch_correct.malformed _ _ _ ids (Theory.wire_query_none foreign ns es)

theorem theoryMatch_malformed {sig : Theory.Signature} {ns es} (malformed : sig.query ns es = none)
    (ids) : Executable.theoryMatch sig.flags sig.free sig.ac ns es ids = #[#[0]] :=
  exportedTotalMatch_correct.malformed _ _ _ ids ((Theory.wire_query sig ns es).trans malformed)

theorem theoryMatchExists_correct {sig : Theory.Signature} {ns es d p} (ids)
    (decoded : sig.query ns es = some ⟨d,p⟩) :
    (Executable.theoryMatchExists sig.flags sig.free sig.ac ns es ids = 1 ∧
        ∃ σ, Matching.Matches p σ ∧ Matching.Scoped p (TotalMatchWire.Bindable ids) σ) ∨
      (Executable.theoryMatchExists sig.flags sig.free sig.ac ns es ids = 2 ∧
        ¬ ∃ σ, Matching.Matches p σ ∧ Matching.Scoped p (TotalMatchWire.Bindable ids) σ) :=
  exportedTotalMatchExists_correct.valid _ _ _ ids _ _ ((Theory.wire_query sig ns es).trans decoded)

theorem theoryMatchExists_ambient {sig : Theory.Signature} {ns es d p} (ids)
    (decoded : sig.query ns es = some ⟨d,p⟩) (extra : Signature) :
    Executable.theoryMatchExists sig.flags sig.free sig.ac ns es ids = 1 ↔
      ∃ σ, Matching.Matches (SignatureExtension.query extra p) σ ∧
        Matching.Scoped (SignatureExtension.query extra p) (TotalMatchWire.Bindable ids) σ :=
  exportedTotalMatchExists_ambient ids ((Theory.wire_query sig ns es).trans decoded) extra

theorem theoryMatchExists_foreign {flags free ac} (foreign : Theory.Signature.ofWire flags free ac = none)
    (ns es ids) : Executable.theoryMatchExists flags free ac ns es ids = 0 :=
  exportedTotalMatchExists_correct.malformed _ _ _ ids (Theory.wire_query_none foreign ns es)

theorem theoryMatchExists_malformed {sig : Theory.Signature} {ns es}
    (malformed : sig.query ns es = none) (ids) :
    Executable.theoryMatchExists sig.flags sig.free sig.ac ns es ids = 0 :=
  exportedTotalMatchExists_correct.malformed _ _ _ ids ((Theory.wire_query sig ns es).trans malformed)

/-! ### Tables -/

/-- What `.accepted` means: the table of the theory, its builtin rules and the
user rules, decodes and is certified (`exportedCertifyTable_sound`). -/
theorem theoryCertify_sound {T : Theory.Table} {fuel}
    (hit : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted) :
    ∃ d rs, T.input = some ⟨d,rs,[]⟩ ∧ CertifiedTableWire.Certified rs := by
  obtain ⟨d,rs,decoded,certified⟩ := exportedCertifyTable_sound hit
  exact ⟨d,rs,(Theory.wire_table T).symm.trans decoded,certified⟩

/-- `exportedCertifyTable_subterm` on the table of the theory. -/
theorem theoryCertify_subterm {T : Theory.Table} {d rs q} (decoded : T.input = some ⟨d,rs,q⟩)
    (cls : SubtermTable.Presentation rs) (fuel : UInt64) :
    Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted :=
  exportedCertifyTable_subterm ((Theory.wire_table T).trans decoded) cls fuel

/-- Every valid combination of the builtins, without user symbols or rules, is
certified at every budget. -/
theorem theoryCertify_builtin (sig : Theory.Signature) (valid : sig.valid) (noFree : sig.free = #[])
    (noAC : sig.ac = 0) (fuel : UInt64) :
    Executable.theoryCertify sig.flags #[] 0 #[] #[] fuel = .accepted := by
  have packet := Theory.wirePacket_valid (T := { sig with nodes := #[], rules := #[] }) valid
  simp only [noFree, noAC] at packet
  have certified := Theory.builtin_certified sig valid noFree noAC fuel
  unfold Executable.theoryCertify Executable.certifyTable
  rw [packet]
  exact certified

/-- A valid combination of builtins without user symbols or rules decodes to
exactly its builtin rules, and that table is certified. -/
theorem theoryTable_builtin (sig : Theory.Signature) (valid : sig.valid) (noFree : sig.free = #[])
    (noAC : sig.ac = 0) :
    ∃ d rs, ({ sig with nodes := #[], rules := #[] } : Theory.Table).input = some ⟨d,rs,[]⟩ ∧
      sig.builtinEquations d = some rs ∧ CertifiedTableWire.Certified rs := by
  have hit : Executable.theoryCertify ({ sig with nodes := #[], rules := #[] } : Theory.Table).flags
      ({ sig with nodes := #[], rules := #[] } : Theory.Table).free
      ({ sig with nodes := #[], rules := #[] } : Theory.Table).ac #[] #[] 0 = .accepted := by
    show Executable.theoryCertify sig.flags sig.free sig.ac #[] #[] 0 = .accepted
    rw [noFree, noAC]
    exact theoryCertify_builtin sig valid noFree noAC 0
  obtain ⟨d,rs,decoded,certified⟩ := theoryCertify_sound hit
  exact ⟨d,rs,decoded,Theory.input_builtinRules decoded rfl,certified⟩

theorem theoryCertify_foreign {flags free ac} (foreign : Theory.Signature.ofWire flags free ac = none)
    (nodes rules fuel) : Executable.theoryCertify flags free ac nodes rules fuel = .rejected := by
  have spec := CertifiedTableWire.correct (Theory.wirePacket flags free ac nodes rules).ds
    (Theory.wirePacket flags free ac nodes rules).ns (Theory.wirePacket flags free ac nodes rules).es fuel
  rw [(Theory.wire_none (nodes := nodes) (rules := rules) foreign).1 #[]] at spec
  exact spec

/-- A table of the theory that does not decode is rejected. -/
theorem theoryCertify_malformed {T : Theory.Table} (malformed : T.input = none) (fuel : UInt64) :
    Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .rejected := by
  have spec := CertifiedTableWire.correct (Theory.wirePacket T.flags T.free T.ac T.nodes T.rules).ds
    (Theory.wirePacket T.flags T.free T.ac T.nodes T.rules).ns
    (Theory.wirePacket T.flags T.free T.ac T.nodes T.rules).es fuel
  rw [(Theory.wire_table T).trans malformed] at spec
  exact spec

/-- A table accepted at a budget is accepted at every larger budget. -/
theorem theoryCertify_mono {flags free ac nodes rules} {fuel fuel' : UInt64}
    (hit : Executable.theoryCertify flags free ac nodes rules fuel = .accepted) (le : fuel ≤ fuel') :
    Executable.theoryCertify flags free ac nodes rules fuel' = .accepted :=
  CertifiedTableWire.mono hit le

/-- A table rejected at a budget is accepted at no budget: `.rejected` does not
depend on the budget, and only `.outOfBudget` asks for a larger one. -/
theorem theoryCertify_rejected {flags free ac nodes rules} {fuel : UInt64}
    (h : Executable.theoryCertify flags free ac nodes rules fuel = .rejected) (fuel' : UInt64) :
    Executable.theoryCertify flags free ac nodes rules fuel' ≠ .accepted :=
  CertifiedTableWire.rejected h fuel'

/-- A table rejected at a budget is rejected at every larger budget. -/
theorem theoryCertify_rejected_mono {flags free ac nodes rules} {fuel fuel' : UInt64}
    (h : Executable.theoryCertify flags free ac nodes rules fuel = .rejected) (le : fuel ≤ fuel') :
    Executable.theoryCertify flags free ac nodes rules fuel' = .rejected :=
  CertifiedTableWire.rejected_mono h le

/-- What `true` of the refuter means: the table of the theory, its builtin
rules and the user rules, decodes, and it is not a canonical presentation
(`exportedRefuteTable_sound`). This is the table and the presentation of
`theoryCertify_sound`: `CertifiedTableWire.Certified rs` includes
`CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs))`. -/
theorem theoryRefute_sound {T : Theory.Table} {fuel}
    (hit : Executable.theoryRefute T.flags T.free T.ac T.nodes T.rules fuel = true) :
    ∃ d rs, T.input = some ⟨d,rs,[]⟩ ∧
      ¬ CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) := by
  obtain ⟨d,rs,decoded,refuted⟩ := exportedRefuteTable_sound hit
  exact ⟨d,rs,(Theory.wire_table T).symm.trans decoded,refuted⟩

/-- The certifier and the refuter never both accept one table, whatever
their budgets. -/
theorem theoryRefute_certified {T : Theory.Table} {budget fuel}
    (certified : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted) :
    Executable.theoryRefute T.flags T.free T.ac T.nodes T.rules fuel = false := by
  cases hit : Executable.theoryRefute T.flags T.free T.ac T.nodes T.rules fuel with
  | false => rfl
  | true =>
    obtain ⟨d,rs,decoded,refuted⟩ := theoryRefute_sound hit
    obtain ⟨d',rs',decoded',_,can,_⟩ := theoryCertify_sound certified
    rw [decoded] at decoded'
    cases decoded'
    exact (refuted can).elim

/-! ### Reduction -/

/-- Once `theoryCertify` accepts a table, every reduction call on that same
table replies with the unique normal form of its term, or with a request for
more depth. -/
theorem theoryReduce_certified {poll : Unit → Bool} (quiet : poll () = false) {T : Theory.Table}
    {extra root n d rs t budget} (decoded : T.reduceInput extra root = some ⟨d,rs,t⟩)
    (hit : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted) :
    SessionReductionWire.Answer d rs t
        (Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n) ∨
      Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[3]] :=
  exportedSessionReduce_certified quiet ((Theory.wire_reduce T extra root).trans decoded) hit

/-- Once `theoryCertify` accepts a table, every reduction call on that same
table replies with the unique normal form at every depth that bounds all
rewrite paths from its term. -/
theorem theoryReduce_complete {poll : Unit → Bool} (quiet : poll () = false) {T : Theory.Table}
    {extra root d rs t budget} (decoded : T.reduceInput extra root = some ⟨d,rs,t⟩)
    (hit : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted) (n : UInt64)
    (within : CheckedReduction.Within (TableAmbient.liftRules rs) n.toNat t) :
    SessionReductionWire.Answer d rs t
      (Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n) :=
  exportedSessionReduce_complete quiet ((Theory.wire_reduce T extra root).trans decoded) hit n within

/-- `exportedSessionReduce_correct` on the table of the theory and the term at
`root` of `extra`. -/
theorem theoryReduce_correct {poll : Unit → Bool} (quiet : poll () = false) {T : Theory.Table}
    {extra root d rs t} (decoded : T.reduceInput extra root = some ⟨d,rs,t⟩)
    (certified : CertifiedTableWire.Certified rs) :
    (∀ n, SessionReductionWire.Answer d rs t
        (Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n) ∨
      Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[3]]) ∧
    ∀ n : UInt64, CheckedReduction.Within (TableAmbient.liftRules rs) n.toNat t →
      SessionReductionWire.Answer d rs t
        (Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n) :=
  ⟨fun n => (exportedSessionReduce_correct quiet).valid _ _ _ _ _ n _ _ _
      ((Theory.wire_reduce T extra root).trans decoded) certified,
    (exportedSessionReduce_correct quiet).completes _ _ _ _ _ _ _ _
      ((Theory.wire_reduce T extra root).trans decoded) certified⟩

theorem theoryReduce_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (nodes rules extra root n) :
    Executable.theoryReduce poll flags free ac nodes rules extra root n = #[#[0]] :=
  (exportedSessionReduce_correct quiet).malformed _ _ _ _ _ n
    ((Theory.wire_none (nodes := nodes) (rules := rules) foreign).2.2.1 _ _)

theorem theoryReduce_malformed {poll : Unit → Bool} (quiet : poll () = false) {T : Theory.Table}
    {extra root} (malformed : T.reduceInput extra root = none) (n) :
    Executable.theoryReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[0]] :=
  (exportedSessionReduce_correct quiet).malformed _ _ _ _ _ n
    ((Theory.wire_reduce T extra root).trans malformed)

theorem theoryReduce_interrupted (poll : Unit → Bool) (flags free ac nodes rules extra root n) :
    Executable.theoryReduce poll flags free ac nodes rules extra root n = #[#[4]] ↔ poll () = true :=
  exportedSessionReduce_interrupted poll _ _ _ _ _ n

/-- `exportedPathReduce_correct` on the table of the theory and the term at
`root` of `extra`. -/
theorem theoryPathReduce_correct {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra root d t rs} (decoded : T.pathInput extra root = some ⟨d,rs,[t]⟩)
    (n : UInt64) :
    (∃ u, CheckedReductionWire.Decodes d
        (Executable.theoryPathReduce poll T.flags T.free T.ac T.nodes T.rules extra root n) u ∧
      NormalForm (ruleRoot rs) t u ∧
      ∀ extra : Signature, NormalForm (ruleRoot (SignatureExtension.query extra rs))
        (SignatureExtension.embed extra t) (SignatureExtension.embed extra u)) ∨
    (Executable.theoryPathReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[2]] ∧
      (¬ ReferenceReduction.Bound rs ∨
        ∃ u, Reduces (ruleRoot rs) t u ∧ Normal (ruleRoot rs) u ∧ ¬ ∀ k, HasSort t k → HasSort u k)) ∨
    (Executable.theoryPathReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[3]] ∧
      ReferenceReduction.Bound rs ∧ ¬ CheckedReduction.Within rs n.toNat t) :=
  (exportedPathReduce_correct quiet).valid _ _ _ _ n _ _ _ ((Theory.wire_path T extra root).trans decoded)

theorem theoryPathReduce_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (nodes rules extra root n) :
    Executable.theoryPathReduce poll flags free ac nodes rules extra root n = #[#[0]] :=
  (exportedPathReduce_correct quiet).malformed _ _ _ _ _
    (Theory.wire_path_none (nodes := nodes) (rules := rules) foreign extra root)

theorem theoryPathReduce_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra root} (malformed : T.pathInput extra root = none) (n) :
    Executable.theoryPathReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[0]] :=
  (exportedPathReduce_correct quiet).malformed _ _ _ _ _ ((Theory.wire_path T extra root).trans malformed)

/-- A user rule root outside the table's own rows is rejected for every query. -/
theorem theoryPathReduce_ruleRoot {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {i : UInt64} (mem : i ∈ T.rules) (bad : T.nodes.size ≤ i.toNat)
    (extra root n) :
    Executable.theoryPathReduce poll T.flags T.free T.ac T.nodes T.rules extra root n = #[#[0]] :=
  theoryPathReduce_malformed quiet (Theory.pathInput_out_of_bounds mem bad extra root) n

theorem theoryPathReduce_interrupted (poll : Unit → Bool) (flags free ac nodes rules extra root n) :
    Executable.theoryPathReduce poll flags free ac nodes rules extra root n = #[#[4]] ↔
      poll () = true :=
  exportedPathReduce_interrupted poll _ _ _ _ n

/-! ### Variants -/

/-- `exportedSessionVariantCheck_correct` on the table of the theory and the
observations and family of `extra`. -/
theorem theoryVariantCheck_correct {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots family d rs q members}
    (decoded : T.checkInput extra roots family = some ⟨d,rs,q,members⟩) (fuel work : UInt64) :
    (Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
        #[#[1]] ∨
      (∃ reason index, Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots
        family fuel work = #[#[2,reason,index]]) ∨
      Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
        #[#[3]]) ∧
    (Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
        #[#[1]] →
      CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
      ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
        rows.length = members.length ∧
        ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) :=
  ⟨(exportedSessionVariantCheck_correct quiet).status _ _ _ _ _ _ fuel work _ _ _ _
      ((Theory.wire_check T extra roots family).trans decoded),
    (exportedSessionVariantCheck_correct quiet).accepted _ _ _ _ _ _ fuel work _ _ _ _
      ((Theory.wire_check T extra roots family).trans decoded)⟩

/-- Once `theoryCertify` accepts a table, a family accepted on a call on that
same table is a complete set of variants of the observations, with exactly the
proposed substitutions on their variables. -/
theorem theoryVariantCheck_certified {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots family fuel work d rs q members budget}
    (decoded : T.checkInput extra roots family = some ⟨d,rs,q,members⟩)
    (hit : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted)
    (accepted : Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family
      fuel work = #[#[1]]) :
    ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
      rows.length = members.length ∧
      ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v :=
  exportedSessionVariantCheck_certified quiet ((Theory.wire_check T extra roots family).trans decoded)
    hit accepted

/-- `exportedSessionVariantCheck_decides` on the table of the theory. -/
theorem theoryVariantCheck_decides {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots family d rs q members}
    (decoded : T.checkInput extra roots family = some ⟨d,rs,q,members⟩) :
    VariantCheckWire.Decision (TableAmbient.liftRules rs) q members fun fuel work =>
      Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work :=
  exportedSessionVariantCheck_decides quiet _ _ _ _ _ _ _ _ _ _
    ((Theory.wire_check T extra roots family).trans decoded)

/-- Once `theoryCertify` accepts a table, a call on that same table whose depth
exceeds every rewrite path from the terms the check has to normalize, and
whose work limit is zero or covers the narrowing layers of the members, never
replies with status 3, and replies with status 1 exactly when the family is
closed. -/
theorem theoryVariantCheck_complete {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots family d rs q members budget}
    (decoded : T.checkInput extra roots family = some ⟨d,rs,q,members⟩)
    (hit : Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted)
    (fuel work : UInt64)
    (deep : ∀ t, VariantCertificate.Demand (ruleRoot (TableAmbient.liftRules rs)) q members t →
      CheckedReduction.Within (TableAmbient.liftRules rs) fuel.toNat t)
    (funded : work = 0 ∨ ¬VariantCertificate.Overcharged
      (ruleRoot (TableAmbient.liftRules rs)) q members work.toNat) :
    Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work ≠
        #[#[3]] ∧
      (Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
          #[#[1]] ↔
        VariantCertificate.Closed (ruleRoot (TableAmbient.liftRules rs)) q members) :=
  exportedSessionVariantCheck_complete quiet ((Theory.wire_check T extra roots family).trans decoded) hit
    fuel work deep funded

theorem theoryVariantCheck_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (nodes rules extra roots family fuel work) :
    Executable.theoryVariantCheck poll flags free ac nodes rules extra roots family fuel work = #[#[0]] :=
  (exportedSessionVariantCheck_correct quiet).malformed _ _ _ _ _ _ fuel work
    ((Theory.wire_none (nodes := nodes) (rules := rules) foreign).2.2.2 _ _ _)

theorem theoryVariantCheck_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots family} (malformed : T.checkInput extra roots family = none)
    (fuel work) :
    Executable.theoryVariantCheck poll T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
      #[#[0]] :=
  (exportedSessionVariantCheck_correct quiet).malformed _ _ _ _ _ _ fuel work
    ((Theory.wire_check T extra roots family).trans malformed)

theorem theoryVariantCheck_interrupted (poll : Unit → Bool)
    (flags free ac nodes rules extra roots family fuel work) :
    Executable.theoryVariantCheck poll flags free ac nodes rules extra roots family fuel work = #[#[4]] ↔
      poll () = true :=
  exportedSessionVariantCheck_interrupted poll _ _ _ _ _ _ fuel work

/-! ### Maude's variants

`theoryMaudeVariants` takes the table and the observations of
`theoryVariantCheck` (`flags free ac nodes rules extra roots`) and, besides,
rank words and fuel for the generator of Maude's listings and the equations of
the Maude module (node rows `module` and the two sides of each equation,
`sides`), which decide the order of the listing. The statements hold for every
value of the ranks, the fuel and the module. The reply is the give-up word
`#[#[3, r]]`, or `#[1, n]`, `n` rows that extend `extra`, and a family that
`theoryVariantCheck` decodes, on the same table and observations, to the
members of a complete set of variants. The export gives up when its fuel or
its work runs out, when the module's equations are not AC-coherent (an
AC-headed left side does not absorb one more factor), on an observation with
a kind-level product of an operator at the top of a left side, when the module's equations and the table's rules are not
instances of each other, and when a structural check of the search or of its
family fails. The reason word `r` says which (`TamarinAlgebra.TheoryMaudeVariants`);
it is advice to the caller, and no statement depends on it. -/

/-- Whatever the ranks and the fuel, the observations of a decoded call get the
give-up word or a family that the variant check decodes, on the same table
and observations, to the members of a complete set of variants: the
conclusion of `theoryVariantCheck_correct` for an accepted family. -/
theorem theoryMaudeVariants_correct {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots d rs q} (decoded : T.checkInput extra roots #[] = some ⟨d, rs, q, []⟩)
    (ranks fuel module sides) :
    (∃ r, Executable.theoryMaudeVariants poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module
        sides = #[#[3, r]]) ∨
      ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
        Executable.theoryMaudeVariants poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module
            sides =
          #[#[1, more.size.toUInt64]] ++ more ++ family ∧
        T.checkInput (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
        (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
          ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
            rows.length = members.length ∧
            ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
  rw [theoryMaudeVariants_quiet quiet]
  exact TheoryMaudeVariants.run_correct decoded ranks fuel module sides

/-- Which variants, in which order, with which names, and when and why the
give-up word: when the caller's `poll` says go on, the reply is exactly that of
the frozen reference (`TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsReference`, recorded in
`BehaviourManifest.txt`). -/
theorem theoryMaudeVariants_behaviour {poll : Unit → Bool} (quiet : poll () = false)
    (flags free ac nodes rules extra roots ranks fuel module sides) :
    Executable.theoryMaudeVariants poll flags free ac nodes rules extra roots ranks fuel module sides =
      TheoryMaudeVariants.Reference.run flags free ac nodes rules extra roots ranks fuel module sides := by
  rw [theoryMaudeVariants_quiet quiet]
  rfl

theorem theoryMaudeVariants_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (nodes rules extra roots ranks fuel module sides) :
    Executable.theoryMaudeVariants poll flags free ac nodes rules extra roots ranks fuel module sides =
      #[#[0]] := by
  rw [theoryMaudeVariants_quiet quiet]
  exact TheoryMaudeVariants.run_foreign foreign nodes rules extra roots ranks fuel module sides

theorem theoryMaudeVariants_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots} (malformed : T.checkInput extra roots #[] = none) (ranks fuel module sides) :
    Executable.theoryMaudeVariants poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module
      sides = #[#[0]] := by
  rw [theoryMaudeVariants_quiet quiet]
  exact TheoryMaudeVariants.run_malformed malformed ranks fuel module sides

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. -/
theorem theoryMaudeVariants_interrupted (poll : Unit → Bool) (flags free ac nodes rules extra roots ranks fuel
    module sides) :
    Executable.theoryMaudeVariants poll flags free ac nodes rules extra roots ranks fuel module sides = #[#[4]] ↔
      poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      rw [theoryMaudeVariants_quiet quiet] at reply
      exact absurd reply (TheoryMaudeVariants.run_answers _ _ _ _ _ _ _ _ _ _ _)
  · intro stop
    rw [Executable.theoryMaudeVariants]
    exact Interrupt.run_stopped stop _ _

end Theory

end TamarinAlgebra

/-! ## Typed API

`TamarinAlgebra/Api.lean` calls the theory exports above on terms written as
Lean values (`Api.Term`, `Api.Theory`), with a `poll` that never says stop.
Each statement below says what the export an operation calls replies, read
through the encoding and decoding of `TamarinAlgebra.Api`, about the
denotations of the operation's inputs and outputs (`Api.Theory.denote`,
`Api.Theory.problem`, `Api.Theory.equations`, `Api.Theory.Denotes`,
`Api.Theory.DenotesVariant`) in the signature of the theory
(`Api.Theory.Sig`: its declared symbols and every name). Each is proved from
the statements of the exports above, which its proof names, and the lemmas of
`TamarinAlgebra/Api/`. A reply `.gaveUp` claims nothing; `unify_unsatisfiable`,
`matchTerms_answers` and `reduce_complete` say where it cannot occur, and
`_malformed` says when `.malformed` does. The section follows
`end TamarinAlgebra` so that `Tests/check_audit.py`, which assembles the
statements above with the text of the runtime, leaves it out: the typed API
imports the compiled runtime. -/

namespace TamarinAlgebra.Api
open Rewriting MaudeOperations

/-! ### Unification -/

/-- Every answer denotes a unifier, the answers form a complete set of
unifiers of the equations, and none moves a variable outside them. -/
theorem unify_correct {T : Theory} {eqs : List (Term × Term)} {answers : List Subst}
    (h : unify T eqs = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ CompleteSet p σs ∧
      ∀ σ ∈ σs, DomainRestricted p σ :=
  unify_correct_of (fun decoded answered => theoryUnify_ambient rfl decoded answered) h

/-- The empty family proves that the equations have no solution. -/
theorem unify_empty {T : Theory} {eqs : List (Term × Term)} (h : unify T eqs = .answer []) :
    ∃ p, T.problem eqs = some p ∧ ¬ p.Satisfiable := by
  obtain ⟨p, σs, hp, al, complete, _⟩ := unify_correct h
  cases σs with
  | nil => exact ⟨p, hp, (complete_empty_iff p).mp complete⟩
  | cons => exact al.elim

/-- Equations without a solution, written in words, get the empty family. -/
theorem unify_unsatisfiable {T : Theory} {eqs : List (Term × Term)} {P : Problem T.Sig}
    (valid : T.signature.valid = true) (hP : T.problem eqs = some P) (enc : encodable T.signature (sides eqs) = true)
    (unsolvable : ¬ P.Satisfiable) : unify T eqs = .answer [] :=
  unify_unsatisfiable_of (fun decoded none => theoryUnify_unsatisfiable rfl decoded none) valid hP enc unsolvable

theorem unify_malformed (T : Theory) (eqs : List (Term × Term)) :
    unify T eqs = .malformed ↔ (T.signature.valid && (T.problem eqs).isSome) = false :=
  unify_malformed_iff T eqs

/-! ### Matching -/

/-- Every answer denotes a match that binds only variables of `bindable`, and
every such match agrees with an answer on the variables of the patterns. -/
theorem matchTerms_correct {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable}
    {answers : List Subst} (h : matchTerms T eqs bindable = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ Matching.Complete p (· ∈ bindable) σs :=
  matchTerms_correct_of (fun ids decoded => theoryMatch_ambient ids decoded) h

/-- The matcher answers every query that can be written in words and whose
bindable pattern variables are told apart by identifier. -/
theorem matchTerms_answers {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable}
    {P : Problem T.Sig} {ids : Array UInt64} (valid : T.signature.valid = true) (hP : T.problem eqs = some P)
    (enc : encodable T.signature (sides eqs) = true) (hids : bindableIds eqs bindable = some ids) :
    ∃ answers, matchTerms T eqs bindable = .answer answers :=
  matchTerms_answers_of (fun ids decoded => theoryMatch_correct ids decoded) valid hP enc hids

theorem matchTerms_malformed (T : Theory) (eqs : List (Term × Term)) (bindable : List Variable) :
    matchTerms T eqs bindable = .malformed ↔ (T.signature.valid && (T.problem eqs).isSome) = false :=
  matchTerms_malformed_iff T eqs bindable

/-! ### Certification -/

/-- The rules of the theory, its builtin rules and the user rules, are range
restricted, a canonical presentation over every name, and have the finite
variant property. -/
theorem certify_sound {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    ∃ R, T.equations = some R ∧ ReferenceReduction.Bound R ∧ CanonicalPresentation (ruleRoot R) ∧
      FiniteVariantProperty (ruleRoot R) :=
  certify_sound_of (fun hit => theoryCertify_sound hit) h

/-- A theory accepted at a budget is accepted at every larger budget. -/
theorem certify_mono {T : Theory} {budget budget' : Nat} (h : certify T budget = .accepted)
    (le : budget ≤ budget') : certify T budget' = .accepted :=
  certify_mono_of (fun hit le => theoryCertify_mono hit le) h le

/-- A theory rejected at a budget is accepted at no budget: `.rejected` does not
depend on the budget, and only `.outOfBudget` asks for a larger one. -/
theorem certify_rejected {T : Theory} {budget : Nat} (h : certify T budget = .rejected) (budget' : Nat) :
    certify T budget' ≠ .accepted :=
  certify_rejected_of (fun h fuel' => theoryCertify_rejected h fuel') h budget'

/-- A theory rejected at a budget is rejected at every larger budget. -/
theorem certify_rejected_mono {T : Theory} {budget budget' : Nat} (h : certify T budget = .rejected)
    (le : budget ≤ budget') : certify T budget' = .rejected :=
  certify_rejected_mono_of (fun h le => theoryCertify_rejected_mono h le) h le

/-! ### Reduction -/

/-- On a certified theory, an answer denotes the unique normal form of the
term. -/
theorem reduce_correct {T : Theory} {budget : Nat} {t : Term} {fuel : Nat} {u : Term}
    (c : certify T budget = .accepted) (h : reduce T t fuel = .answer u) :
    ∃ R t' u', T.equations = some R ∧ T.denote t = some t' ∧ T.denote u = some u' ∧
      ReductionReply (ruleRoot R) t' u' :=
  reduce_correct_of (fun hit => theoryCertify_sound hit)
    (fun decoded hit => theoryReduce_certified rfl decoded hit)
    (fun malformed n => theoryReduce_malformed rfl malformed n) c h

/-- On a certified theory, a term that can be written in words gets an answer
whenever `fuel` bounds every rewrite path from it. -/
theorem reduce_complete {T : Theory} {budget : Nat} {t : Term} {fuel : Nat} {y : TamarinAlgebra.Term T.Sig}
    (c : certify T budget = .accepted) (fits : T.callFits [t] = true) (hy : T.denote t = some y) :
    ∃ R, T.equations = some R ∧
      (CheckedReduction.Within R (clamp fuel).toNat y → ∃ u, reduce T t fuel = .answer u) :=
  reduce_complete_of (fun hit => theoryCertify_sound hit)
    (fun decoded hit n within => theoryReduce_complete rfl decoded hit n within) c fits hy

theorem reduce_malformed (T : Theory) (t : Term) (fuel : Nat) :
    reduce T t fuel = .malformed ↔ (T.wellFormed && (T.denote t).isSome) = false :=
  reduce_malformed_iff T t fuel

/-! ### Variants -/

/-- A typed answer includes successful certification of the same theory
at the supplied fuel. -/
theorem variants_certified {T : Theory} {ts : List Term} {fuel : Nat} {rows : List Variant}
    (h : variants T ts fuel = .answer rows) : certify T fuel = .accepted := by
  unfold variants at h
  split at h
  · cases h
  split at h
  · cases h
  exact Classical.byContradiction (by assumption)

/-- On a certified theory, the answer denotes a complete family of variants
of the terms, each with values that are normal forms of its instance. -/
theorem variants_correct {T : Theory} {budget : Nat} {ts : List Term} {fuel : Nat} {rows : List Variant}
    (c : certify T budget = .accepted) (h : variants T ts fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' :=
  variants_correct_of (fun hit => theoryCertify_sound hit)
    (fun decoded hit => theoryReduce_certified rfl decoded hit)
    (fun malformed n => theoryReduce_malformed rfl malformed n)
    (fun decoded ranks fuel module sides => theoryMaudeVariants_correct rfl decoded ranks fuel module sides)
    (fun malformed ranks fuel module sides => theoryMaudeVariants_malformed rfl malformed ranks fuel module sides)
    c h

theorem variants_malformed (T : Theory) (ts : List Term) (fuel : Nat) :
    variants T ts fuel = .malformed ↔ (T.wellFormed && (ts.mapM T.denote).isSome) = false :=
  variants_malformed_iff T ts fuel

/-! ### Checking a family of variants -/

/-- A typed answer includes successful certification of the same theory
at the supplied fuel. -/
theorem variantsCheck_certified {T : Theory} {ts : List Term} {family : List Subst} {fuel : Nat} {rows : List Variant}
    (h : variantsCheck T ts family fuel = .answer rows) : certify T fuel = .accepted := by
  unfold variantsCheck at h
  split at h
  · cases h
  split at h
  · cases h
  exact Classical.byContradiction (by assumption)

/-- On a certified theory, an answer of the check denotes a complete family
of variants of the terms, each with values that are normal forms of its
instance: the conclusion of `variants_correct`. -/
theorem variantsCheck_correct {T : Theory} {budget : Nat} {ts : List Term} {family : List Subst} {fuel : Nat}
    {rows : List Variant} (c : certify T budget = .accepted) (h : variantsCheck T ts family fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' :=
  variantsCheck_correct_of (fun hit => theoryCertify_sound hit)
    (fun decoded hit => theoryReduce_certified rfl decoded hit)
    (fun malformed n => theoryReduce_malformed rfl malformed n)
    (fun decoded hit accepted => theoryVariantCheck_certified rfl decoded hit accepted)
    c h

theorem variantsCheck_malformed (T : Theory) (ts : List Term) (family : List Subst) (fuel : Nat) :
    variantsCheck T ts family fuel = .malformed ↔
      (T.wellFormed && (ts.mapM T.denote).isSome && ((familyTerms family).mapM T.denote).isSome) = false :=
  variantsCheck_malformed_iff T ts family fuel

/-! ### The stated equations and a caller's own rules

`Theory.equations` are the denotations of `Theory.builtinRules`, a table of
data in a fixed variable numbering and argument order, followed by the user
rules. The rules marked in that table are AC extension rules, redundant over
the unmarked ones: the stated equations (`Theory.statedRules`) and every table
between them and the rules have the reductions and replies of the rules
(`equations_stated_canonical`). A caller with its own list of rules, in its
own numbering, argument order and association, checks it with
`Theory.rulesAgree` and reads the same of its table (`rulesAgree_canonical`). -/

/-- The rules of a theory are the denotations of its builtin rules, as data,
followed by the user rules. -/
theorem equations_builtinRules (T : Theory) :
    T.equations = (do
      guard (T.rules.all fun e => !e.1.hasName && !e.2.hasName)
      T.problem ((T.builtinRules.map fun r => (r.1, r.2.1)) ++ T.rules)) :=
  equations_builtinRules_of T

/-- What `certify_sound`, `reduce_correct` and `variants_correct` say of the
rules of a theory holds of its stated equations, and of every table between
them and the rules: range restriction and the canonical presentation carry
over, and the finite variant property, reduction replies and variant replies
are the same. -/
theorem equations_stated_canonical {T : Theory} {R : Problem T.Sig} (h : T.equations = some R) :
    ∃ E, T.problem T.statedRules = some E ∧ (∀ e ∈ E, e ∈ R) ∧
      ∀ E' : Problem T.Sig, (∀ e ∈ E, e ∈ E') → (∀ e ∈ E', e ∈ R) →
        (ReferenceReduction.Bound R → ReferenceReduction.Bound E') ∧
        (CanonicalPresentation (ruleRoot R) → CanonicalPresentation (ruleRoot E')) ∧
        (FiniteVariantProperty (ruleRoot E') ↔ FiniteVariantProperty (ruleRoot R)) ∧
        (∀ t u, ReductionReply (ruleRoot E') t u ↔ ReductionReply (ruleRoot R) t u) ∧
        (∀ q avoid rows, VariantReply (ruleRoot E') q avoid rows ↔ VariantReply (ruleRoot R) q avoid rows) :=
  equations_stated_canonical_of h

/-- A list of rules that agrees with the rules of the theory modulo B
(`Theory.rulesAgree`: each of its rules is an instance of a rule of the theory,
and each stated equation an instance of one of its rules) denotes a table with
the reductions, normal forms and replies of the rules: what `certify_sound`,
`reduce_correct` and `variants_correct` say of the rules holds of it, and range
restriction and the canonical presentation carry over. It says nothing of
`StepModulo` (a step of the table is a step of the rules, not conversely), nor
of `CheckedReduction.Within` and the fuel of `reduce`, which stay about the
rules of the theory. -/
theorem rulesAgree_canonical {T : Theory} {L : List (Term × Term)} {R : Problem T.Sig}
    (h : T.equations = some R) (agree : T.rulesAgree L = true) :
    ∃ P, T.problem L = some P ∧
      (∀ a b, Reduces (ruleRoot P) a b ↔ Reduces (ruleRoot R) a b) ∧
      (∀ t, Normal (ruleRoot P) t ↔ Normal (ruleRoot R) t) ∧
      (ReferenceReduction.Bound R → ReferenceReduction.Bound P) ∧
      (CanonicalPresentation (ruleRoot R) → CanonicalPresentation (ruleRoot P)) ∧
      (FiniteVariantProperty (ruleRoot P) ↔ FiniteVariantProperty (ruleRoot R)) ∧
      (∀ t u, ReductionReply (ruleRoot P) t u ↔ ReductionReply (ruleRoot R) t u) ∧
      (∀ q avoid rows, VariantReply (ruleRoot P) q avoid rows ↔ VariantReply (ruleRoot R) q avoid rows) :=
  rulesAgree_canonical_of (fun hm => matchTerms_correct hm) h agree

/-! ### The signature, the names and equality modulo B

What a client needs to read the terms of `Theory.Sig T` without the layout of
that signature. Its free, commutative and AC symbols are written by the
symbols `Theory.freeSym`, `Theory.cSym` and `Theory.acSym`; on a valid
signature (a certified theory has one, `certify_valid`) those are exactly the
symbols that `Theory.freeSymbols`, `Theory.cSymbols` and `Theory.acSymbols`
list, with the arities (`sig_symbols`), and no two symbols are written alike
(`sig_injective`). Without natural numbers every symbol and every argument has
sort msg (`sig_sorts`). The names are the atoms (`sig_names`). The matcher
decides equality modulo B (`matchTerms_equivB`, `Theory.equalModB`,
`equalModB_iff`). -/

/-- A certified theory has a valid signature. -/
theorem certify_valid {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    T.signature.valid = true :=
  certify_valid_of h

/-- On a valid signature, the symbols that write the free, commutative and AC
symbols of the theory are those that `Theory.freeSymbols` (with the number of
arguments), `Theory.cSymbols` and `Theory.acSymbols` list. -/
theorem sig_symbols {T : Theory} (valid : T.signature.valid = true) :
    (∀ f, (T.freeSym f, T.Sig.arity f) ∈ T.freeSymbols) ∧
    (∀ f, T.cSym f ∈ T.cSymbols) ∧ (∀ f, T.acSym f ∈ T.acSymbols) ∧
    (∀ g n, (g, n) ∈ T.freeSymbols → ∃ f, T.freeSym f = g ∧ T.Sig.arity f = n) ∧
    (∀ g ∈ T.cSymbols, ∃ f, T.cSym f = g) ∧ (∀ g ∈ T.acSymbols, ∃ f, T.acSym f = g) :=
  sig_symbols_of valid

/-- On a valid signature, different symbols of the theory, of one kind or of
two, are written by different symbols. -/
theorem sig_injective {T : Theory} (valid : T.signature.valid = true) :
    (∀ f f', T.freeSym f = T.freeSym f' → f = f') ∧ (∀ f f', T.cSym f = T.cSym f' → f = f') ∧
    (∀ f f', T.acSym f = T.acSym f' → f = f') ∧ (∀ f f', T.freeSym f ≠ T.cSym f') ∧
    (∀ f f', T.freeSym f ≠ T.acSym f') ∧ (∀ f f', T.cSym f ≠ T.acSym f') :=
  sig_injective_of valid

/-- Without natural numbers, every symbol of the theory has sort msg and
arguments of sort msg. -/
theorem sig_sorts {T : Theory} (nat : T.signature.nat = false) :
    (∀ f, T.Sig.outputSort f = .msg ∧ ∀ i, T.Sig.inputSort f i = .msg) ∧
    (∀ f, T.Sig.cSort f = .msg) ∧ (∀ f, T.Sig.acSort f = .msg) :=
  sig_sorts_of nat

/-- The atoms of the theory are the names, one for each identifier and sort,
of that sort; `.name id s` denotes the name `T.name id s`. -/
theorem sig_names (T : Theory) :
    (∀ a : T.Sig.Atom, T.name (T.nameOf a).1 (T.nameOf a).2 = a) ∧
    (∀ i s, T.nameOf (T.name i s) = (i, s)) ∧
    (∀ i s, T.Sig.atomSort (T.name i s) = s) ∧
    (∀ i s, T.denote (.name i s) = some (.atom (T.name i s))) :=
  sig_names_of T

/-- Matching `x` on `y` with no variable bindable answers a nonempty list
exactly when the denotations of `x` and `y` are equal modulo B. -/
theorem matchTerms_equivB {T : Theory} {x y : Term} {a b : TamarinAlgebra.Term T.Sig} {answers : List Subst}
    (hx : T.denote x = some a) (hy : T.denote y = some b) (h : matchTerms T [(x, y)] [] = .answer answers) :
    answers ≠ [] ↔ EquivB a b := by
  obtain ⟨p, σs, hp, al, c⟩ := matchTerms_correct h
  have hp' : p = [⟨a, b⟩] := by
    simp [Theory.problem, hx, hy] at hp
    exact hp.symm
  subst hp'
  have len := al.length
  constructor
  · intro ne
    cases σs with
    | nil => cases answers with
      | nil => exact absurd rfl ne
      | cons => simp at len
    | cons σ _ =>
      obtain ⟨m, sc⟩ := c.sound σ List.mem_cons_self
      have idσ : σ.apply a = a := by
        have : σ.image = TamarinAlgebra.Term.var := funext fun v => sc v (fun h => by simpa using h.2)
        simp [Substitution.apply, this]
      simpa [idσ] using m ⟨a, b⟩ List.mem_cons_self
  · intro e
    obtain ⟨σ, hσ, -⟩ := c.covers Substitution.identity
      (fun q hq => by simp at hq; subst hq; simpa using e) (fun _ _ => rfl)
    intro hnil
    subst hnil
    cases σs with
    | nil => exact List.not_mem_nil hσ
    | cons => simp at len

/-- `Theory.equalModB` is `true` exactly when the signature is valid, the rows
of the two terms fit in words (`encodable`), and their denotations are equal
modulo B. -/
theorem equalModB_iff {T : Theory} {x y : Term} {a b : TamarinAlgebra.Term T.Sig}
    (hx : T.denote x = some a) (hy : T.denote y = some b) :
    T.equalModB x y = true ↔ T.signature.valid = true ∧ encodable T.signature [x, y] = true ∧ EquivB a b := by
  have hp : T.problem [(x, y)] = some [⟨a, b⟩] := by simp [Theory.problem, hx, hy]
  constructor
  · intro h
    cases e : matchTerms T [(x, y)] [] with
    | answer answers =>
      have ne : answers ≠ [] := by
        rintro rfl
        simp [Theory.equalModB, e] at h
      have v : (T.signature.valid && (T.problem [(x, y)]).isSome) = true := by
        cases c : (T.signature.valid && (T.problem [(x, y)]).isSome)
        · have := (matchTerms_malformed T [(x, y)] []).2 c
          rw [e] at this
          cases this
        · rfl
      simp only [Bool.and_eq_true] at v
      exact ⟨v.1, matchTerms_encodable e, (matchTerms_equivB hx hy e).1 ne⟩
    | gaveUp | malformed => simp [Theory.equalModB, e] at h
  · rintro ⟨valid, enc, eq⟩
    obtain ⟨ids, hids⟩ := bindableIds_nil [(x, y)]
    obtain ⟨answers, e⟩ := matchTerms_answers valid hp enc hids
    have ne := (matchTerms_equivB hx hy e).2 eq
    cases answers with
    | nil => exact absurd rfl ne
    | cons => simp [Theory.equalModB, e]

/-- Both Boolean answers of the checked comparator decide equality modulo B. -/
theorem equalModBChecked_correct {T : Theory} {x y : Term} {result : Bool}
    (h : T.equalModBChecked x y = .answer result) :
    ∃ a b, T.denote x = some a ∧ T.denote y = some b ∧ (result = true ↔ EquivB a b) := by
  unfold Theory.equalModBChecked at h
  cases e : matchTerms T [(x, y)] [] with
  | malformed | gaveUp => simp [e] at h
  | answer answers =>
    obtain ⟨p, _, hp, _, _⟩ := matchTerms_correct e
    cases hx : T.denote x with
    | none => simp [Theory.problem, hx] at hp
    | some a =>
      cases hy : T.denote y with
      | none => simp [Theory.problem, hx, hy] at hp
      | some b =>
        refine ⟨a,b,rfl,rfl,?_⟩
        rw [← matchTerms_equivB hx hy e]
        cases answers <;> simp [e] at h ⊢ <;> simp [← h]

end TamarinAlgebra.Api

open Lean Meta in
/-- Lean 4.36 compiles constructor indices using a runtime tag read. Check the
    exact primitive and its argument, and reduce the logical function on every
    constructor to check it returns the corresponding tag. -/
private def checkedCtorIndex (env : Environment) (name impl : Name) : MetaM Bool := do
  let some ind := isCtorIdxCore? env name | return false
  unless impl == name.str "_impl" && Compiler.getImplementedBy? env name == some impl &&
      ind.numCtors > 1 && !ind.isUnsafe && !Compiler.LCNF.isRuntimeBuiltinType ind.name do
    return false
  if ← isPropFormerType ind.type then return false
  let casesOn ← getConstInfo (mkCasesOnName ind.name)
  unless casesOn.levelParams.length > ind.levelParams.length do return false
  let some (.defnInfo logical) := env.find? name | return false
  let some (.defnInfo runtime) := env.find? impl | return false
  unless logical.safety == .safe && runtime.safety == .unsafe &&
      logical.levelParams == ind.levelParams && runtime.levelParams == ind.levelParams &&
      logical.type == runtime.type do return false
  let us := ind.levelParams.map mkLevelParam
  forallTelescope logical.type fun args result => do
    unless args.size == ind.numParams + ind.numIndices + 1 && result == mkConst ``Nat do
      return false
    let value := args.back!
    let ty := mkAppN (mkConst ind.name us) args.pop
    unless (← inferType value) == ty do return false
    let tag := mkApp2 (mkConst ``getObjTagNat [← getLevel ty]) ty value
    unless runtime.value == (← mkLambdaFVars args tag) do return false
    for ctorName in ind.ctors do
      let ctor ← getConstInfoCtor ctorName
      let agrees ← forallTelescope ctor.type fun fields target => do
        let constructed := mkAppN (mkConst ctorName us) fields
        let idx := mkApp (mkAppN (mkConst name us) target.getAppArgs) constructed
        withTransparency .all <| isDefEq idx (mkNatLit ctor.cidx)
      unless agrees do return false
    return true

/-!
CI audit of project declarations, including private helpers and
helpers outside the TamarinAlgebra namespace. Keep this in the root module so it
sees every specification and runtime import.
Only Lean's standard logical axioms are allowed. In particular, `sorryAx`,
custom solver axioms, and native-evaluation proof shortcuts fail CI verification.
The audit rejects project uses of `implemented_by`, `extern`, value initializers,
and unsafe definitions. Lean's generated constructor tags must pass the checks
above to qualify for the sole exception for `implemented_by` and unsafe code.
Checked `csimp` equalities remain available for compiler optimizations.
The C ABI symbol mapping is pinned for every export. A contract export is
mentioned by a theorem of this file. A proposer export is mentioned by none:
nothing is promised about its output, and it is listed only so that no export
exists without review. Adding an ABI entry requires reviewing its class.
Bundled Init/Std/Lean definitions remain trusted, along with the Lean compiler,
runtime, and Rust/C FFI. This is not a sandbox against malicious metaprograms:
an imported module could redefine this command. `Tests/ExportAudit.lean` repeats
these checks on the compiled modules from outside and rejects such modules.
Only that audit compares the contract with its records: the exports and the
statements of the theorems of this file with `ExportManifest.txt`, and every
definition those statements depend on with `SpecManifest.txt`. This command
checks neither. `Tests/check_audit.py` checks that the two export lists below and
the manifest name the same exports in the same classes.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  -- Exports with a contract: each is mentioned by a theorem of this file.
  let contractExports : List (Name × Name) := [
    (``TamarinAlgebra.Executable.unpackConjunction, `tamarin_unpack_conjunction),
    (``TamarinAlgebra.Executable.nameUnifiers, `tamarin_name_unifiers),
    (``TamarinAlgebra.Executable.theoryUnify, `tamarin_theory_unify),
    (``TamarinAlgebra.Executable.theoryMaudeUnify, `tamarin_theory_maude_unify),
    (``TamarinAlgebra.Executable.theoryFactoredUnify, `tamarin_theory_factored_unify),
    (``TamarinAlgebra.Executable.theoryUnifyCheck, `tamarin_theory_unify_check),
    (``TamarinAlgebra.Executable.theoryUnifyChecked, `tamarin_theory_unify_checked),
    (``TamarinAlgebra.Executable.theoryUnifyExists, `tamarin_theory_unify_exists),
    (``TamarinAlgebra.Executable.theoryMatch, `tamarin_theory_match),
    (``TamarinAlgebra.Executable.theoryMatchExists, `tamarin_theory_match_exists),
    (``TamarinAlgebra.Executable.theoryCertify, `tamarin_theory_certify),
    (``TamarinAlgebra.Executable.theoryRefute, `tamarin_theory_refute),
    (``TamarinAlgebra.Executable.theoryPathReduce, `tamarin_theory_path_reduce),
    (``TamarinAlgebra.Executable.theoryReduce, `tamarin_theory_reduce),
    (``TamarinAlgebra.Executable.theoryVariantCheck, `tamarin_theory_variant_check),
    (``TamarinAlgebra.Executable.theoryMaudeVariants, `tamarin_theory_maude_variants)]
  -- Proposer exports carry no contract. The caller uses the proposed names only
  -- as a proposal that `tamarin_name_unifiers` has to accept, and reads the
  -- naming tables with the other only in a test, so no theorem of this file
  -- may mention them. Their theorems are in `TamarinAlgebra/Proposers.lean`.
  let proposerExports : List (Name × Name) := [
    (``TamarinAlgebra.Executable.applyNames, `tamarin_apply_names),
    (``TamarinAlgebra.Executable.proposeUnifierNames, `tamarin_propose_unifier_names)]
  let expectedExports := contractExports ++ proposerExports
  for (name, symbol) in expectedExports do
    unless getExportNameFor? env name == some symbol do
      throwError "Required verified export {name} must map to {symbol}"
  -- A theorem of this module is a contract statement. None may speak about a
  -- proposer, and every contract export needs one.
  let mut stated : NameSet := {}
  for (name, info) in env.constants.map₂.toList do
    if let .thmInfo t := info then
      for used in t.type.getUsedConstants do
        if proposerExports.any (·.1 == used) then
          throwError "contract theorem {name} mentions the proposer export {used}"
        stated := stated.insert used
  for (name, symbol) in contractExports do
    unless stated.contains name do
      throwError "contract export {name} ({symbol}) is mentioned by no theorem of this module"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    let fromTrustedModule := match env.getModuleIdxFor? name with
      | none => false
      | some idx =>
        let root := moduleNames[idx.toNat]!.getRoot
        root == `Init || root == `Std || root == `Lean
    if !fromTrustedModule || (`TamarinAlgebra).isPrefixOf (privateToUserName name) then
      checked := checked + 1
      if let some symbol := getExportNameFor? env name then
        unless expectedExports.contains (name, symbol) do
          throwError "Unapproved project export {name} maps to {symbol}"
      if let some replacement := Compiler.getImplementedBy? env name then
        unless ← Elab.Command.liftTermElabM <| checkedCtorIndex env name replacement do
          throwError "{name} has unchecked implemented_by replacement {replacement}"
      if isExtern env name then
        throwError "{name} has unchecked extern implementation"
      if let some initializer := getInitFnNameFor? env name then
        throwError "{name} has unchecked runtime initializer {initializer}"
      if info.isUnsafe then
        unless ← Elab.Command.liftTermElabM <| checkedCtorIndex env name.getPrefix name do
          throwError "{name} is an unsafe project declaration"
      for ax in ← collectAxioms name do
        unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
          throwError "{name} depends on unapproved axiom {ax}"
  if checked == 0 then
    throwError "No Tamarin declarations found by the axiom audit"
  logInfo m!"Axiom and executable-replacement audit passed for {checked} project declarations"
