# Verified algebra for Tamarin

This Lake package specifies the algebra operations that Tamarin currently asks Maude to perform.
Rust links the Lean library in-process with the `lean-unification` feature. The goal is to run
the prover with no Maude binary and let developers replace the search algorithms under fixed
correctness and completion contracts. Today, the native backends complete some full protocol proofs.
The acceptance criterion is mathematical soundness and completeness on the original query under Tamarin’s theory assumptions.
Maude comparisons check compatibility and expose discrepancies. A native backend never uses an
incomplete family of variants: where no contract export lists one, the session stops. A three-rule
regression whose equation is not AC-coherent, on which Maude's listing misses a variant, exercises
that error. [Theory](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/fixtures/native_ac_marker_trace.spthy) · [Test](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/native_backend.rs)

With `--algebra-backend=proved-only`, every unification, matching and reduction request that
reaches the backend is answered by the reply of a contract export, and the constraint solver of
tamarin-rs sends it every unification (its equation store's included), every normal-form
verdict and every match; the other two backends settle many of these in Rust first. What Rust
still decides on proved-only (composing and reading proved answers, shape tests, equality of
canonical terms, the rules built from variants, the variants a theory supplies itself) is listed
in the README of tamarin-rs under "What is trusted". A family of variants is the reply of the contract export
`tamarin_theory_maude_variants`: as it is on a table the certifier accepted, and on any other
table only once the contract export `tamarin_theory_variant_check` accepted it (see the contract
and the gate, below); where it does not answer, the session stops.
Unification and directional matching operate modulo the declared free/C/AC symbols.
Reduction and variants operate on the combined user and builtin equation table. On
a range-restricted canonical presentation, reduction reaches the unique normal form.
Variant generation additionally requires the finite variant property. Both reference
drivers retry unfinished stages while the budget and result fit the numeric interface.
[Active-table reference](TamarinAlgebra/Variants/Narrowing/CompleteNarrowing.lean) · [Export contracts](TamarinAlgebra/Contract.lean)

**Layout.**

| Path | What it holds |
| --- | --- |
| [`TamarinAlgebra/Spec.lean`](TamarinAlgebra/Spec.lean) | Start here: imports the specification in reading order and walks through it. |
| [`TamarinAlgebra/Spec/`](TamarinAlgebra/Spec/) | The specification: every definition a contract statement depends on, and nothing else but a few explanatory lemmas. Its modules import only each other, Lean's library and, for the declaration reader, `TamarinAlgebra/Runtime/Wire/Whole.lean`. [`Spec/Wire/`](TamarinAlgebra/Spec/Wire/) holds the definitions about encodings: how an export reads its words and how a reply is read. |
| [`TamarinAlgebra/Contract.lean`](TamarinAlgebra/Contract.lean) | The contract, and proof root: every public theorem is a contract statement, pinned by the audit. Its header lists them by operation. |
| [`TamarinAlgebra/Runtime.lean`](TamarinAlgebra/Runtime.lean) | Every `@[export]`. Its import closure, with [`TamarinAlgebra/Runtime/Wire/Whole.lean`](TamarinAlgebra/Runtime/Wire/Whole.lean), is the library Rust links. |
| `TamarinAlgebra/Runtime/` | Executable code, with the `@[csimp]` equations of a few of its functions. |
| [`TamarinAlgebra/Api.lean`](TamarinAlgebra/Api.lean) | The typed API: six contract exports called on terms written as Lean values. Its proofs are in `TamarinAlgebra/Api/`, its statements in the proof root ([below](#the-typed-api)). |
| `TamarinAlgebra/`, the rest | The reference code, the proofs, and code that is proved where it is defined. A module name that occurs in both `TamarinAlgebra/Runtime/` and another directory names the code in `TamarinAlgebra/Runtime/` and what is proved about it in the other, usually in one namespace. A module whose definitions moved to `Spec/` keeps its name and the facts about them, and imports its `Spec/` module. |
| [`TamarinAlgebra/Proposers.lean`](TamarinAlgebra/Proposers.lean) | Unpinned theorems: coverage statements stated through reference procedures, library facts. |
| [`TamarinAlgebra.lean`](TamarinAlgebra.lean) | The catalogue: imports the library so that the two proof roots build all of it. |
| `Tests/` | Regression tests, each run by [CI](../.github/workflows/ci.yml); the export audit `ExportAudit.lean` and its mutation tests `check_audit.py`; `check_readme_spec.py`, which checks that the definitions the top-level README quotes are the source; the Maude comparison `check_maude_operations.py`. `NativeCoverage.lean` is run by a tamarin-rs test. |
| `ExportManifest.txt`, `SpecManifest.txt`, `BehaviourManifest.txt` | The records the audit compares the compiled modules with (below). |

`TamarinAlgebra/` is grouped by subsystem, and `TamarinAlgebra/Runtime/` mirrors the same directories for the
executable code of each:

| Directory | What it holds |
| --- | --- |
| [`Spec/`](TamarinAlgebra/Spec/) | The specification (above). |
| [`Core/`](TamarinAlgebra/Core/) | Facts about terms, sorts, substitutions and equality modulo the axioms that every other directory uses. |
| [`Theory/`](TamarinAlgebra/Theory/) | The theory of a Tamarin file as tables, and the builtin theories: [`Pairing/`](TamarinAlgebra/Theory/Pairing/), [`DH/`](TamarinAlgebra/Theory/DH/), [`Bilinear/`](TamarinAlgebra/Theory/Bilinear/), [`Xor/`](TamarinAlgebra/Theory/Xor/). |
| [`AC/`](TamarinAlgebra/AC/) | Unification modulo associativity and commutativity as linear systems: the systems ([`System/`](TamarinAlgebra/AC/System/)), their bases of solutions ([`Basis/`](TamarinAlgebra/AC/Basis/)), feasibility tests ([`Feasibility/`](TamarinAlgebra/AC/Feasibility/)) and the homogeneous case ([`Homogeneous/`](TamarinAlgebra/AC/Homogeneous/)). |
| [`Unify/`](TamarinAlgebra/Unify/) | Unification of whole conjunctions: the total unifier ([`Total/`](TamarinAlgebra/Unify/Total/)), the combination of theories ([`Mixed/`](TamarinAlgebra/Unify/Mixed/)) and the naming of answers ([`Answers/`](TamarinAlgebra/Unify/Answers/)). |
| [`Match/`](TamarinAlgebra/Match/) | Matching. |
| [`Rewrite/`](TamarinAlgebra/Rewrite/) | Reduction to normal form, and the certified rewrite tables ([`Tables/`](TamarinAlgebra/Rewrite/Tables/)), with the certifier and the refuter of convergence. |
| [`Variants/`](TamarinAlgebra/Variants/) | Variants: narrowing ([`Narrowing/`](TamarinAlgebra/Variants/Narrowing/)), joining the variants of subterms ([`Join/`](TamarinAlgebra/Variants/Join/)) and the checker of a proposed family ([`Check/`](TamarinAlgebra/Variants/Check/)). |
| [`Maude/`](TamarinAlgebra/Maude/) | The ports of Maude 3.5.1 that reproduce its answers in its order: unification ([`Unify/`](TamarinAlgebra/Maude/Unify/)), `get variants` ([`Variants/`](TamarinAlgebra/Maude/Variants/)) and its use on a theory's tables ([`TheoryVariants/`](TamarinAlgebra/Maude/TheoryVariants/)). These ports are derived from Maude's source and carry its licence (see the [top-level README](../README.md#licence)). |
| [`Wire/`](TamarinAlgebra/Wire/) | The exports' packet code and its proofs (the decoders themselves are in `Spec/Wire/`), with fixed packets used by tests ([`Fixtures/`](TamarinAlgebra/Wire/Fixtures/)). |

The directories do not appear in namespaces: `TamarinAlgebra/Rewrite/Tables/CertifiedTable.lean`
declares its names under `TamarinAlgebra.CertifiedTable`.

A module of `TamarinAlgebra/` or `TamarinAlgebra/Runtime/` has one or more of these roles, and `TamarinAlgebra.lean`
lists the modules it imports under the first that applies:

- **specification**: the modules of `TamarinAlgebra/Spec/`, which define every constant of
  `SpecManifest.txt` but the exports, defined in `TamarinAlgebra/Runtime.lean`, and the
  declaration reader `Whole.declarations` with its `Whole.Decl`, which is runtime code of
  `TamarinAlgebra/Runtime/Wire/Whole.lean`;
- **reference code**: defines a constant of `BehaviourManifest.txt` (104 modules: the port of
  Maude's unifier `MaudeUnify*`, the generator of Maude's listings `MaudeVariants*` and
  `TheoryMaudeVariants`, and the library code they run, the total unifier and the variant
  checker among it; four of them are under `Spec/` and listed as specification);
- **runtime code and contract proofs**: in the import closure of `TamarinAlgebra/Runtime.lean`, or needed
  by a theorem of `TamarinAlgebra/Contract.lean`;
- **unpinned proofs**: needed only by `TamarinAlgebra/Proposers.lean` and by tests;
- **test support**: needed only by tests.

Both proof roots import `TamarinAlgebra.lean`, so the import graph shows no module as unused: what uses a
module has to be read from the compiled declarations and from what the tests elaborate.
Modules that none of these roles needed were removed; the lemmas of theirs that a remaining
module used moved into it. Later the same was done declaration by declaration: a declaration
that no contract or proposer theorem, export or CI test reaches, through its statement, its
proof, its code or a `csimp` replacement, was removed, and so were the tests that exercised
only such declarations.

## Run the experimental backends

The native link supports host builds on x86_64 GNU Linux. Use elan/Lake, a C toolchain and GNU `ar`,
`nm` and `objcopy`. The package pins the Lean version. [Toolchain](lean-toolchain)

From the tamarin-rs repository root, build and run a proof that needs a witness shared across two substitution
images.

```sh
cargo build --release --features lean-unification
target/release/tamarin-rs --algebra-backend=proved-only --prove crates/tamarin-prover/tests/fixtures/native_shared_offset.spthy
```

| Backend | Behavior |
| --- | --- |
| `maude` | The default in Maude-only builds. Rust front ends answer some requests themselves (free unification, normal-form shortcuts of reduction) and send the rest to a Maude subprocess. |
| `native` | The default in the reviewed Lean-enabled consumer. Starts no Maude. Runs the code of the Maude backend, Rust front ends included, and hands every request that backend would send to Maude to proved exports: unification to the port of Maude's unifier (`tamarin_theory_maude_unify`, and `tamarin_theory_unify` where it gives up), variants to `tamarin_theory_maude_variants` first, matching and reduction to the exports `proved-only` uses. |
| `proved-only` | Needs the feature and starts no Maude. Every unification, match and reduction request that reaches the backend is answered by the reply of a contract export. A family of variants is the reply of `tamarin_theory_maude_variants` on a certified table, and otherwise passes `tamarin_theory_variant_check`. Without certification, the caller still needs independent evidence of canonicality for that table. |

Both native backends support batch, interactive and variants modes; the installation self-test
rejects them. Unsupported queries and native failures produce errors. A native failure is shared
across session handles. Batch checks the session before publishing output. Library callers that
recover from algebra errors must likewise call `AlgebraSession::check_backend_status` before using
their results. The native backends refuse to start while `TAM_RS_VERIFY_REDUCE_NF` (an oracle that
compares a normal-form shortcut with Maude's reply) is set.
[Backend selection](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/algebra_backend.rs) ·
[No-Maude CLI tests](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/native_backend.rs)

`TAM_RS_NATIVE_REFERENCE=reduce` changes how the native backends answer reductions: they
skip the memo of reductions and accept the convergence premise for a table the certifier did not
accept. Unification and matching always use their contract exports alone. A protocol regression
combines user-defined AC, subterm and ground-result equations, pairing and DH exponent cancellation.
[Theory](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/fixtures/native_mixed_subterms.spthy)
The tests reach unification, matching and reduction without a session through the hidden module
`test_support` (`unify_modulo_attributes`, `match_modulo_attributes`,
`reduction_for_convergent_theory`), which is no supported API.
[Rust API](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/lean_unification.rs)

## What an implementation must prove

The acceptance target is `MaudeOperations.Reference sig rules` for the module Tamarin emits.
The upstream Haskell and Rust adapters issue the same four algebra commands. Installation probes
and module initialization are separate. Rules and enabled builtins determine the active theory,
including DH, bilinear pairing, multiset, natural numbers, XOR and user-declared free or AC symbols.
[Whole-module contract](TamarinAlgebra/Spec/MaudeOperations.lean) · [Reference assembly](TamarinAlgebra/Variants/Narrowing/FoldingNarrowing.lean#L161) · [Upstream command builders](https://github.com/tamarin-prover/tamarin-prover/blob/573a43953195d83e62fdbe32fc98253031bca60f/lib/term/src/Term/Maude/Process.hs#L194) · [Rust adapter](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/algebra_session.rs) · [Module printer](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_print.rs) · [Active equations](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_sig.rs) · [Upstream signature](https://github.com/tamarin-prover/tamarin-prover/blob/573a43953195d83e62fdbe32fc98253031bca60f/lib/term/src/Term/Maude/Signature.hs#L187)

The basis B consists of the declared free, binary commutative (C) and associative-commutative (AC)
symbols. Pure AC preserves multiplicities and has no unit. The command domain includes arity-correct
applications at Maude's kind level. A ground natural-number sum containing a public name can match
itself modulo AC even though it has no Tamarin sort. A `Msg` variable cannot bind to that sum.
[Algebra](TamarinAlgebra/Spec/Algebra.lean) · [Lean regression proofs](Tests/MaudeOperations.lean) · [Maude 3.5.1 regression queries](Tests/check_maude_operations.py)

| Command | Required answer | Lean and Maude 3.5.1 sources |
| --- | --- | --- |
| `unify` | A finite family of sort-respecting substitutions that solve the whole conjunction modulo B. Every solution, including a nonground one, factors through one answer using one substitution on all query variables. A complete empty family proves impossibility. | [Unification](TamarinAlgebra/Spec/Unification.lean) · [Maude unification](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Mixfix/unify.cc) |
| `match` | All assignments to the bindable pattern variables, up to B on their images. The subject and any pattern variables frozen by the caller stay rigid. A Boolean query asks whether an assignment exists. | [Matching](TamarinAlgebra/Spec/Matching.lean) · [Maude pattern and subject search](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Mixfix/match.cc#L42-L127) |
| `reduce` | A reachable, irreducible result for the input, including open terms, using the active rewrite equations modulo B. On a convergent, sort-preserving presentation, all normal forms agree modulo B. | [Rewriting](TamarinAlgebra/Spec/Rewriting.lean) · [Maude reduction](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Mixfix/execute.cc#L245-L269) |
| `get variants` | A finite covering family of normalized substitutions and values. A single further substitution explains every binding and position in a packed query modulo B, without another reduction. Rust retains the bindings and must be able to recover the values by substituting and reducing. | [Variants](TamarinAlgebra/Spec/Variants.lean) · [Reconstruction](TamarinAlgebra/Proposers.lean) · [Packed rule queries](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-theory/src/tools/rule_variants.rs) · [Rust reply parser](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_parse.rs) · [Maude initialization](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Higher/variantSearch.cc#L215-L295) · [Printed rows and incomplete search](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Mixfix/getVariants.cc#L119-L174) |

Maude reduces the initial variant and narrows with executable equations marked `[variant]`.
Tamarin marks every emitted equation this way, so reduction and variants share one table.
Core Maude additionally requires explicit coherence modulo the axioms for variant narrowing.
Tamarin emits the active rules directly. Some builtin tables include AC extension equations.
User tables receive no general coherence completion in the printer. With the bare rule
`plus(f(Z),a) = g(Z)`, Maude 3.5.1 reduces inside a larger AC product and omits the
`X = a` variant of `plus(f(c),b,X)`. Adding the explicit remainder to both sides recovers it.
The Lean contract requires this solution. Lean proves that adding the remainder rule preserves
every contextual rewrite and the full variant contract. It also exposes every such rewrite at
the whole root of a well-sorted AC product. Comparisons with Maude variant enumeration assume coherence of the actual emitted table.
[Conservative equation extensions](TamarinAlgebra/AC/System/ACEquationExtensions.lean) · [Maude’s explicit coherence requirement](https://maude.lcc.uma.es/maude31-manual-html/maude-manualch21.html) · [Pinned Maude probe](Tests/check_maude_operations.py) · [Active tables](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_sig.rs) · [Equation emission](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_print.rs)

Tamarin uses plain `get variants`, which permits redundant answers. Tamarin requires convergent user theories with the
finite variant property and leaves these conditions unchecked. The total reference must establish
completion on its full domain. A bounded export must establish completion on its advertised domain
and distinguish exhaustion, interruption and unsupported input from a complete answer.
[Maude narrowing equation selection](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Higher/variantNarrowingSearchState.cc#L150-L175) · [Equation printer](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/maude_print.rs) · [Tamarin's theory assumptions](https://github.com/tamarin-prover/tamarin-prover/blob/573a43953195d83e62fdbe32fc98253031bca60f/manual/src/004_cryptographic-messages.md#L129-L143)

### The contract and the gate

The exports fall into two classes, listed in [`ExportManifest.txt`](ExportManifest.txt).

**Contract exports** are the sixteen whose reply the Rust backend may use as the answer. Each is
mentioned by theorems of the proof root [`TamarinAlgebra/Contract.lean`](TamarinAlgebra/Contract.lean), and those theorems
are the whole of what is promised to a caller. Fourteen of them take the theory of a Tamarin file
(`TamarinAlgebra.Theory`, below) instead of declaration words: the caller sends the builtin flags, the
arities of its other free symbols, the number of its user AC symbols and, for a table, its user
rules, and the export builds the declarations and the builtin rules itself. A reduction or
variant-check call takes its certificate as `theoryCertify … = .accepted` on the same table arguments.
Each of them but `tamarin_theory_unify_checked` replies `#[#[0]]`, 0, `false` or `.rejected` to arguments that
are not those of a valid signature (`_foreign`) and to a query or table that does not decode
(`_malformed`); that export's reply is made of the replies of two others.

| Export | What a reply means | Where it may decline |
| --- | --- | --- |
| `tamarin_theory_unify` | The reply decodes to a complete, sound, domain-restricted family of unifiers of the decoded query, also in every extension of the caller's signature (`theoryUnify_correct`, `_ambient`). | `#[#[0]]` on a malformed packet, or when one answer of the family adds more than `2^64 - bound` distinct variables to the query, `bound` being the least identifier above the query's variables (`TotalUnifyWire.Packet.Overflows`): the unifier names the variables it adds by consecutive identifiers from that bound (`UnifierDensity.verified_dense`). The witness includes an out-of-range identifier. Never on a query without solutions (`_unsatisfiable`) or a single variable equated to itself (`_variable_self`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_maude_unify` | The query of `tamarin_theory_unify`, with rank words and fuel for the port of Maude's unification algorithm (`TamarinAlgebra.MaudeUnifyExport`). For every value of those: the status row `#[1]` and, for each member of a complete, sound, domain-restricted family of unifiers of the decoded query (the notion of `theoryUnify_correct`), one binding row per query variable, the rows of every member in one order of the query's variables (`theoryMaudeUnify_correct`). Beyond that, the whole reply is pinned: it is, word for word, the reply of the frozen reference `MaudeUnifyExport.Reference.run` (`theoryMaudeUnify_behaviour`, a behaviour statement, below), so the family, its order, the order of the rows, the numbering of the added variables and the give-up word are those of the port as it was pinned. With Maude's ranks they are Maude's; this is checked on the corpus, not proved. | `#[#[3]]` exactly where the frozen reference gives it, which is when the port runs out of fuel or an answer does not fit in words (`_behaviour`); no semantic condition limits it. `#[#[0]]` on a malformed packet (`_foreign`, `_malformed`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_factored_unify` | The query of `tamarin_theory_unify`, with rank words and fuel. The Maude backend's free unifier on the query, then the port of Maude's unification algorithm on the equations it leaves, each answer composed with the free unifier's bindings (`TamarinAlgebra.FactoredMaudeUnify`). For every value of the ranks and the fuel: a reply of the form of `tamarin_theory_unify`'s that decodes to a complete, sound, domain-restricted family of unifiers of the decoded query (`theoryFactoredUnify_correct`), which the naming export reads as it reads that one (`theoryNameFactoredUnifiers_total`, `_natFree`). Nothing is stated about which family, its order or its names; with the Maude backend's ranks, order of variables and names they are that backend's, which is checked on the corpus, not proved. | `#[#[3]]` where the port runs out of fuel or an answer does not fit in words; no semantic condition limits it. `#[#[0]]` on a malformed packet (`_foreign`, `_malformed`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_unify_check` | The query of `tamarin_theory_unify`, a family of substitutions proposed by the caller, written as the rows of a reply of `tamarin_theory_maude_unify` after its status row, and hints. `#[#[1]]`: the rows decode, in one order `vs` of the query's variables, to a complete, sound, domain-restricted family of unifiers of the decoded query, the notion of `theoryUnify_correct` (`theoryUnifyCheck_correct`: the conclusion of `theoryMaudeUnify_correct` for a family the caller supplies). The hints order the search and change no statement. | `#[#[2, reason, index]]` refuses, and carries no guarantee: `1` the rows of member `index` do not name the query's variables in the order of member 0 (index 0: those of member 0 do not name each of them once), `2` a term of member `index` has no sort at or below its variable's, `3` member `index` does not solve every equation modulo the axioms, `4` the member `index` of the family `tamarin_theory_unify` replies is an instance of no proposed member. `#[#[0]]` on a malformed packet (`_foreign`, `_malformed`) or family rows that do not decode. `#[#[3]]` is allowed by `_correct` but never replied. `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_unify_checked` | The arguments of `tamarin_theory_unify_check` without hints. The reply of `tamarin_theory_unify_check` on them, one row, followed by the reply of `tamarin_theory_unify` on the query, from one run of the total unifier (`theoryUnifyChecked_eq`); the check orders its search by hints of its own, and the statements of `tamarin_theory_unify_check` hold for every hints. | Where those two exports decline. |
| `tamarin_theory_unify_exists` | 1 exactly when the decoded query has a unifier and 2 exactly when it has none, also in every signature extension (`theoryUnifyExists_correct`, `_ambient`). No family is listed where the residuals of free factoring and of the alignments of commutative roots are sums of variables at one AC head, all of the sort of that head: a positive solution of the linear system decides. Other queries are decided by listing. | Malformed packets (reply 0). 4 exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_name_unifiers` | Tables that name the variables a family of unifiers adds to its query. The caller reads the reply of `tamarin_theory_unify` through them and in no other way; the reading is specified (`UnifierNames.apply`). A reply that decodes to a family and can be read through the tables reads as that family, or as its members without a variable of the sort of natural numbers, up to an injective renaming of the range of each member, and no name of the range is the name of a query variable of its sort (`exportedNameUnifiers_correct`). With `tamarin_theory_unify`'s own reply the reading is a complete family of unifiers (`theoryNameUnifiers_total`), and for a module without natural numbers it decides every solution without such a variable (`theoryNameUnifiers_natFree`). Without a proposal every name has the hint 0 and an index of no query variable, above every index of the query unless the caller set `low`. The export sees the labels of the query variables and what the caller says the range variables are, never the reply, and the statement assumes nothing about what it is told. | **No limit**: `#[#[0]]` may be the reply to any call. It is the reply when two query variables of one sort have one label, and when no index is left above the query and `low` is not set. A proposal that fails the test of the tables is replaced by the default names. |
| `tamarin_unpack_conjunction` | The rows are the conjunction the packed command denotes, or the clash header (`exportedUnpackConjunction_correct`). | Malformed packets only. |
| `tamarin_theory_match`, `tamarin_theory_match_exists` | The complete set of scoped matches, and 1 or 2 exactly as one exists, also in every signature extension (`theoryMatch_correct`, `_ambient`, `theoryMatchExists_correct`, `_ambient`). | Malformed packets only. |
| `tamarin_theory_certify` | A `CertifyVerdict`, in C the `uint8_t` 0 `rejected`, 1 `accepted`, 2 `outOfBudget`. `.accepted`: the table of the theory, its builtin rules followed by the user rules, decodes, is range restricted, a canonical presentation and has the finite variant property over all ambient names (`theoryCertify_sound`); every larger budget accepts it too (`theoryCertify_mono`). `.rejected`: no budget accepts the table and every larger budget rejects it (`theoryCertify_rejected`, `_rejected_mono`), so a caller need not retry. `.outOfBudget` claims nothing: the certifier's work counter ran out before it accepted, and a larger budget may accept. | `.rejected` is the reply to a malformed packet (`_foreign`, `_malformed`). No refusal is the reply to a decoded table of constructor-pattern rules whose results are subterms or constants (`theoryCertify_subterm`, class `SubtermTable.Presentation`, below), nor to a valid combination of builtins without user symbols or rules, at any budget (`theoryCertify_builtin`). On any other table a refusal carries no information about the table. |
| `tamarin_theory_refute` | `true`: the table of the theory, its builtin rules followed by the user rules, decodes and is not a canonical presentation over all ambient names, the presentation of `theoryCertify_sound` (`theoryRefute_sound`): the left side of one of its rules has two irreducible reducts that differ modulo the declared C and AC laws, so the table is not confluent (`TamarinAlgebra.RefutedTable`). It never accepts a table `theory_certify` accepts (`theoryRefute_certified`). The budget bounds the rewrite tree explored from each left side. | **No limit**: `false` carries no information. It is the reply to a malformed packet, to a table whose conflict needs a term other than a left side, and to one whose rewrite trees exceed the budget. |
| `tamarin_theory_reduce` | On a table `theory_certify` accepted for the same arguments: the unique normal form of the term (`theoryReduce_certified`). | `#[#[3]]` only while some rewrite path from the term has at least `n` steps (`theoryReduce_complete`, stated with `CheckedReduction.Within`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_path_reduce` | Status 1 gives an irreducible reduct that keeps the sorts of the input. Rule roots must index the original table rows. An out-of-range root gives status 0 regardless of query rows (`theoryPathReduce_ruleRoot`, for an uninterrupted call). Not known to be unique. | 2 only if the table is not range restricted or an irreducible reduct lost a sort, 3 only while a rewrite path has at least `n` steps (`theoryPathReduce_correct`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_variant_check` | Status 1 on a canonical presentation: the proposed family is closed, hence a complete set of variants with exactly the proposed substitutions (`theoryVariantCheck_correct`, `_certified`). A rejection names the clause of closedness that fails (`_decides`). | Status 3 only if a term the check has to normalize (`VariantCertificate.Demand`: a term of the query, its instance by a member, or a value of a most general narrowing successor of a member) has a rewrite path at least as long as the depth, or the work limit is nonzero and below the positions of the narrowing layers (`VariantCertificate.Overcharged`); see `_decides`, `_complete` and `variantDemand_bounded`. The finite mathematical bound can exceed UInt64. For every representable depth covering all demanded paths, `Decision.accepts` guarantees a decision with unlimited work on a range-restricted canonical table. `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |
| `tamarin_theory_maude_variants` | The table and observations of `tamarin_theory_variant_check`, with rank words and fuel for the generator of Maude's listings and the equations of the Maude module as Maude reads them (node rows and the two sides of each equation, in module order; `TamarinAlgebra.TheoryMaudeVariants`). For every value of the ranks, the fuel and the module: `#[1, n]`, `n` rows that extend the call's further rows, and a family that `theory_variant_check` decodes, on the same table and observations, to members that, on a canonical presentation, are a complete set of variants of the observations with exactly those substitutions on the observed variables (`theoryMaudeVariants_correct`: the conclusion of `theoryVariantCheck_correct` for an accepted family, without running the check). Beyond that, the whole reply is pinned: it is, word for word, that of the frozen reference `TheoryMaudeVariants.Reference.run` (`theoryMaudeVariants_behaviour`, a behaviour statement, below), so the family, its order, the names, when the export gives up and the reason word are those of the generator as pinned. With Maude's ranks and module the family is Maude's listing in Maude's order; this is checked on the corpus, not proved. | `#[#[3, r]]` exactly where the frozen reference gives it (`_behaviour`), which is when the search runs out of fuel or work, the module's equations are not AC-coherent (an AC-headed left side does not absorb one more factor), an observation has a kind-level product of an operator at the top of a left side, the module's equations and the table's rules are not instances of each other, or a structural check of the search or of its family fails: no semantic condition limits it. The reason word `r` is pinned by `_behaviour` but has no semantic specification: `1` the search ran out of fuel or work, `2` not AC-coherent or such a kind-level product, `3` not the same rules, `4` a structural or end check failed, `5` anything else. `#[#[0]]` on arguments that are no signature or observations that do not decode (`_foreign`, `_malformed`). `#[#[4]]` exactly when the caller's `poll` says stop (`_interrupted`). |

Thirteen of the fourteen theory exports are, by definition, the functions `totalUnify`, `maudeUnify`, `factoredUnify`, `unifyCheck`, `unifyChecked`, `totalUnifyExists`,
`totalMatch`, `totalMatchExists`, `certifyTable`, `refuteTable`, `pathReduce`, `sessionReduce` and
`sessionVariantCheck` of `TamarinAlgebra/Runtime.lean` on the packet of the theory. Those functions take
declaration words and are no exports; what `TamarinAlgebra/Contract.lean` proves of them directly is a set of
private lemmas of the theory statements, not contract. The fourteenth, `tamarin_theory_maude_variants`,
is the search `TheoryMaudeVariants.run`, which takes the theory itself, under the caller's `poll`;
its statements follow from what [`TheoryMaudeVariantsContract`](TamarinAlgebra/Maude/TheoryVariants/TheoryMaudeVariantsContract.lean)
proves of that search.

No correctness statement names a search, a classifier or a reference procedure; only a behaviour
statement does, in the one shape the audit allows (below). A decline is limited
either by a condition on the decoded packet and the rewrite relation, or by a concrete packet, or
by the caller's `poll`. Apart from the decline of the naming export, four replies are not limited everywhere. One is a refusal (`.rejected` or `.outOfBudget`) of `theory_certify`
outside its class and the builtin-only tables: termination, confluence and the finite variant property
are undecidable. Another is the give-up word `#[#[3]]` of `theory_maude_unify`, whose caller then
asks `theory_unify` instead, and so is that of `theory_factored_unify`. The fourth is the give-up word `#[#[3, r]]` of `theory_maude_variants`,
after which the Rust backend stops the session with an error.
There coverage is guarded by the corpus and the benchmarks.

**Checking a proposed family of unifiers.** `tamarin_theory_unify_check` lets the caller use a
family it computed itself, such as the family Maude prints for a request in Maude's order and with
Maude's names, as the answer of a proved backend
([`UnifyFamilyCheck`](TamarinAlgebra/Unify/Total/UnifyFamilyCheck.lean)). A member is read as the substitution that
sends each variable of the shared order `vs` to the term of its row and every other variable to
itself, applied simultaneously: a variable bound to itself, a range with variables of the query,
and a range variable with the identity of a query variable are read as written, and no idempotence
is assumed. The check refuses a member whose rows do not name `vs` in the order of member 0, whose
terms do not have a sort at or below the sort of their variable (`Term.checkSort`), or that does not
make the two sides of every equation equal modulo the axioms (`ReferenceMatching.equal`). It then
lists the complete family `P` of the total unifier (`TotalUnifyWire.family`, the family of
`tamarin_theory_unify`, in its order) and accepts when every member `π` of `P` is an instance of
some member `c` on the query's variables: the matcher finds `θ` with `θ(c(x)) = π(x)` modulo the
axioms for every `x` of `vs`, every variable of the images of `c` bindable. The matcher never
instantiates its subject, and the instance relation of the specification instantiates the general
side only, so the witnesses of `c` and `π` need no renaming apart and no side condition on them is
checked. Every unifier is an instance of a member of `P`, hence of a member of the family. The
family need not be a reordering or renaming of `P`, since neither is minimal: for
`em('P',x) =? em('P',y)` with the commutative `em`, `P` lists `x, y ↦ #1` and `x, y ↦ 'P'`, and the
first alone is accepted. The hint `hints[j]` names the member to try first for the member `j` of `P`;
the others are tried in order after it. [Tests](Tests/TheoryUnifyCheck.lean)

A caller that asks for the family of `tamarin_theory_unify` and for the check of a family it
proposed for the same query can ask `tamarin_theory_unify_checked` instead, which lists `P` once
for both ([`UnifyChecked`](TamarinAlgebra/Unify/Total/UnifyChecked.lean)). It hints, for each member of `P`, a
proposed member whose rows are those of the member up to the numbering of their variables, else
one of the same shape; the verdict of the check does not depend on the hints (`check_hints`).
[Tests](Tests/TheoryUnifyChecked.lean)

The class of `theoryCertify_subterm` is stated on the decoded table alone
([`TamarinAlgebra/Spec/SubtermTable.lean`](TamarinAlgebra/Spec/SubtermTable.lean)):

- every left side is a free application whose arguments contain no operator that heads a left
  side (constructor patterns, with free, C and AC constructors, names and repeated variables);
- the rules of one head either all return the subterm at one common position below the root of
  their left side, or all return one closed term that contains no head of a left side and has
  fewer symbols than the left side;
- every result has the sort of the root of its left side.

These are the equations of pairing, symmetric and asymmetric encryption, signatures (`verify`
returning `true`), revealing signatures, and user equations of the same shape. Not in the class:
a left side with a defined operator below its root (`f(g(x))` where `g` has an equation), a result
that is neither a subterm nor a closed constructor term, a constant result that is not smaller
than its left side (`f(x) = c`), a C or AC operator at the root of a left side, and every table
with an equation of Diffie-Hellman, XOR, bilinear pairing, multisets or natural numbers. The
certifier accepts many such tables (the builtin-only tables, user AC units, defined calls in results),
and nothing in the contract makes it.

**Interruption.** The ten contract exports whose searches can run for a time or allocate memory
exponential in the width of an AC product (`theory_unify`, `theory_maude_unify`, `theory_factored_unify`, `theory_unify_check`, `theory_unify_checked`,
`theory_unify_exists`, `theory_reduce`, `theory_path_reduce`, `theory_variant_check`,
`theory_maude_variants`) take a first argument `poll : Unit → Bool`. Every statement about their answers has
the hypothesis `poll () = false` and is otherwise the statement it was, and the reply is the
interrupted status exactly when `poll () = true`. The searches receive `poll` as an instance
argument `[Interrupt]` and wrap their loops in combinators that are, as definitions, the plain
computation (`Interrupt.guard d x` is `x ()`, `Interrupt.map f xs` is `xs.map f`) and are compiled,
through a proved `@[csimp]` equation, to code that asks `poll` first and returns a default when
told to stop. A proof never sees the question. All instances are equal, so the library's theorems,
which are stated for the default instance, hold for the instance an export builds. A search that
is given no instance (the matchers, the certifier, every proposer) runs as
before and is compiled without the questions. The variant checker hands its instance to every unification,
matching and reduction it runs, and asks itself before every member, every narrowing successor
and every choice of a product. [Combinators and proofs](TamarinAlgebra/Core/Interrupt.lean)

For concurrent cancellation, the Rust caller keeps an `AtomicU8` alive for the entire call,
passes `flag.as_ptr()` and stores 1 with relaxed ordering. C uses a relaxed atomic load.
The flag is only a signal. The remaining watch fields belong exclusively to this call.

Inside Lean the stopping branch is dead: a function on `Unit` has one value. It exists for the C
bridge, whose `poll` is a closure that starts to reply `true` when the Rust caller's request is
cancelled or the call has asked more questions than its work bound, and keeps replying `true`.
Two things are trusted about it, both in [`native/lean_unification.c`](../native/lean_unification.c):

- the bridge hands a reply to its caller only if the closure replied `false` to every question of
  that call, and otherwise releases the reply unread and reports the reason;
- a run in which the closure replied `false` every time is a run of the compiled export with the
  constant function, which is what the theorems describe. This needs nothing of the compiler
  beyond what every export already needs, since the compiled code can observe the closure only by
  calling it.

What an interrupted search computes is therefore irrelevant. The export's own reply `#[#[4]]` is
produced only when the very first question is answered `true`.

**Proposer exports** are the other exports (`proposer` lines of the manifest). Two are left,
`tamarin_propose_unifier_names` and `tamarin_apply_names` (below). The pieces of the specialised variant solvers that ran in
Lean were retired with those solvers: the Rust backend no longer lists a family of variants of its
own. Where the contract export of Maude's listings below does not answer, it stops the session with
an error. The three searches that listed a whole family (`tamarin_fold_variants`,
`tamarin_checked_variants` and `tamarin_general_variants`) were retired before them, after a
measurement on the whole corpus in which, with the contract export made to give up on every
request, none of them answered a request.

*The generator of Maude's listings* ([`MaudeVariantsSearch`](TamarinAlgebra/Maude/Variants/MaudeVariantsSearch.lean),
[request](TamarinAlgebra/Maude/Variants/MaudeVariantsExport.lean)) is the search behind the contract export
`tamarin_theory_maude_variants`: what Maude 3.5.1 lists for `get variants` on the module the
Maude backend writes, its folding variant narrowing on the port of Maude's unifier, under the
caller's ranks, with Maude's order of the variants, of their bindings and Maude's numbering of
their variables. It reproduces Maude's `VariantSearch`, `VariantNarrowingSearchState`,
`UnifierFilter` and `VariantFolder`: positions breadth first, the equations of a position's top
symbol in module order, each unified with the subterm by the port of Maude's unifier, unifiers that
bind a variable of the term to a reducible term dropped, the others filtered by subsumption, new
variants reduced and folded, layers listed in order of creation. It is a total function: every
recursion takes fuel or a structural measure, running out of fuel answers `#[#[3]]`, and its loops
ask the caller's `poll`. Unifications of an equation with a subterm are shared within a call up to
a renaming of the subterm's variables that keeps the order of their slots and names. On the captured
corpus (4,566 distinct requests) it lists exactly the bindings Maude prints, in Maude's order; that
is checked, not proved.

The search runs, with every yes of its matcher checked (`Theory.checked`: a subsumption, a redex
or a rewrite step is used only once its assignment, instantiated, is the subject), behind the
contract export `tamarin_theory_maude_variants` ([`TheoryMaudeVariants`](TamarinAlgebra/Maude/TheoryVariants/TheoryMaudeVariants.lean)),
which takes the theory and observations of `theory_variant_check` with the module's equations and
writes its family as that check's family. It gives up (`#[#[3, r]]`) when the fuel or the work runs
out, and unless the module's equations and the table's rules are instances of each other, an
AC-headed left side absorbs one more factor (`coherent`: without that, Maude's narrowing misses
steps at a part of a product, as for the bare rule above), every product of the observations whose
operator is at the top of a left side has a sort (a product of another operator, such as a fresh
factor of a sum of naturals, may be kind-level: no step can happen at it), every retained variant was narrowed and listed, every variant evicted only for an evicted ancestor is an
instance of a retained one, and every member is normal on the observed variables. The reason word
`r` says which: `1` the search ran out of fuel or work (the same search with the same bounds gives
up again), `2` the equations are not AC-coherent or an observation has a kind-level product of an
operator at the top of a left side, `3` the module's equations and the table's rules are not
instances of each other, `4` a structural or end check of the module, the search or its family failed (a fact wrapper at the top of a left side, a retained
variant not narrowed and listed, an orphan, the size bounds, a member not normal, a variant that
does not fit and a family the variant check refuses), `5` anything else. No statement depends on
it. On the corpus it gives up on 9 requests, the nine of the AC marker fixture, whose table is not
coherent (reason `2`), and lists Maude's bindings on the other 4,557.

Its four statements (`theoryMaudeVariants_foreign`, `_malformed`, `_correct`, `_interrupted`, in the
table above) are proved from what
[`TheoryMaudeVariantsContract`](TamarinAlgebra/Maude/TheoryVariants/TheoryMaudeVariantsContract.lean) proves of the search: a
family closed by descent is a complete set of variants
([`MaudeVariantsClosure`](TamarinAlgebra/Maude/Variants/MaudeVariantsClosure.lean)); the checked answers of the matcher and
the generator's reductions are sound ([`MaudeVariantsSemantics`](TamarinAlgebra/Maude/Variants/MaudeVariantsSemantics.lean));
everything the search offered is an instance of a retained, narrowed and listed variant
([`MaudeVariantsSearchProofs`](TamarinAlgebra/Maude/Variants/MaudeVariantsSearchProofs.lean)); one narrowing step finds a
step for every reducible instance of a variant that keeps its bindings normal
([`MaudeVariantsNarrowProofs`](TamarinAlgebra/Maude/Variants/MaudeVariantsNarrowProofs.lean)); and the family the export
writes is read back by the check as those variants over the table's signature
([`TheoryMaudeVariantsProof`](TamarinAlgebra/Maude/TheoryVariants/TheoryMaudeVariantsProof.lean)). So a family it lists needs no
run of `theory_variant_check`. Both native backends ask this export first. Native uses its family
as it is. Proved-only uses it as it is on a table the certifier accepted and has the checker check
it on any other table. Checking a family does not certify the table. In the latter case the
canonicality premise remains a separate obligation. Where the export does not answer, both
stop the session with an error.

`tamarin_apply_names` is the specified reading of a reply through the tables of
`tamarin_name_unifiers`, as a function the Rust tests compare the backend's reader with;
production does not call it. `tamarin_propose_unifier_names` makes a proposal of names
for `tamarin_name_unifiers` from a family of unifiers with one arm, and the C bridge hands it
straight to that export in the same call (see the names of the range below).

A proposer carries no contract: the output of `tamarin_propose_unifier_names` is only a
proposal that a contract export tests (`tamarin_name_unifiers`), so a wrong proposal costs a
rejection and never a wrong answer, and `tamarin_apply_names` reaches only tests; that is why
nothing has to be promised about either. The Rust backend has one place where a family
of variants is returned (`AlgebraSession::variants`); on native and proved-only that family is the
reply of the contract export `tamarin_theory_maude_variants`, used as it is on a table the
certifier accepted (and on native on any table), and on proved-only on any other table only once
`tamarin_theory_variant_check` accepted it.

### The theory of a Tamarin file

[`TamarinAlgebra/Spec/Wire/Theory.lean`](TamarinAlgebra/Spec/Wire/Theory.lean) fixes the signature and the builtin rewrite rules in
the specification instead of taking them from the caller. A `Theory.Signature` is what the theory
file says: the five equational builtins (`dh`, `xor`, `bp`, `mset`, `nat`; `bp` needs `dh`), the
arities of the other free symbols (user functions and the symbols of the rule-carrying builtins
such as pairing and encryption, whose equations are user rules) and the number of user AC symbols.
The builtins have fixed ids (free `exp 0, inv 1, one 2, DH_neutral 3, zero 4, pmult 5, tone 6`; AC
`mult 0, xor 1, union 2, tplus 3`; C `em 0`), user symbol `i` has id `16 + i`, and every symbol has
sort msg except `tplus : nat nat → nat` and `tone : → nat`. `Signature.symbols` lists them and
`theorySignature_decodes` proves that the declaration words decode to exactly that list. The rules
of DH (13), XOR (3) and bilinear pairing (3) are written as terms there; multisets and natural
numbers have none. A `Theory.Table` adds the user rules as node rows indexed from 0, and
`Table.packet` places the builtin rule rows first and the user rows after them.
`theoryTable_rules` reads the decoded rules back without the rows: they are the builtin rules
as terms of the decoded signature (`Term.denote`, `Signature.builtinEquations`) followed by the
rules of the user's block decoded by itself; `theoryTable_builtin` states that a builtin-only
table decodes to exactly its builtin rules and is certified. The terms of a
call on a table arrive as rows numbered from 0 that may name only each other. Since a session call
receives the same table arguments as `theory_certify`, the identity of the certified table and the
table of the call is no longer an obligation of the caller.

The theorems about proposers that were contract statements are kept, unpinned and without an
owner, in [`TamarinAlgebra/Proposers.lean`](TamarinAlgebra/Proposers.lean), together with the coverage statements
that were stated through reference procedures and the library facts that mention no export. CI
builds that module so the proofs stay alive. Nothing in it is promised to a caller: a theorem
there can be weakened or deleted without review.

**For an optimization**, change any implementation module. A standalone audit reads the compiled
modules without importing them into its own elaboration. It fails unless:

- every export is listed in the manifest exactly once, as `export` or as `proposer`;
- every contract export has a theorem of the proof root, and the kernel statement of every
  public theorem of the proof root is the recorded one (SHA-256 of a canonical encoding);
- every definition those statements depend on, in whatever module it is defined, is the one
  recorded in [`SpecManifest.txt`](SpecManifest.txt) (terms, signatures, substitutions, the
  rewrite relation, the reply specifications and the wire decoders);
- no theorem of the proof root mentions a proposer, and no proposer is in that closure;
- every theorem of the proof root named `…_behaviour` is a behaviour statement of the exact shape
  `∀ args, [poll () = false →] export args = ….Reference.… args'` (below), and every definition
  its reference depends on outside the specification closure is the one recorded in
  [`BehaviourManifest.txt`](BehaviourManifest.txt);
- no module, proposer code included, defines macros, syntax, elaborators or initializers, imports
  `Lean`, replaces compiled code (`implemented_by`, `extern`, unsafe, or partial or opaque code
  behind an export) or uses an unapproved axiom. Proposer code runs in the caller's process, so
  it has to stay ordinary, memory-safe Lean even though its results are not trusted.

CI replays the whole environment of the proof root in the kernel. Cargo builds run the proof
root and the audit unless `TAMARIN_ALGEBRA_SKIP_PROOFS=1` is set for an unproved experiment.

The foreign interface is checked at both joints by the Cargo build. The C bridge
([`native/lean_unification.c`](../native/lean_unification.c)) is compiled against the
declarations Lean generated for its exports. The Rust declarations of the bridge's functions and
structs, and of the five Lean exports that take machine words only and need no bridge function,
are generated from the bridge's source and from those declarations
([`build.rs`](../build.rs), [`src/lib.rs`](../src/lib.rs)). The Rust backend declares none by
hand, and a test of `tamarin-term` fails on an `extern "C"` block in its sources. A call that
disagrees with the bridge in the number or type of an argument or in the result does not compile.

A definition that a contract statement depends on (a wire decoder, a semantic predicate) cannot
be changed in place: the audit fails until an owner regenerates the record. Add a faster copy,
prove it equal (a `@[csimp]` equality needs no other change) and leave the original. Everything
else can be changed in place, including the unifier, the matcher, the table classifier, the
reducers and every proposer: no statement reaches them, except reference code, below. The
`contractTyped` list of the audit, which used to exempt the verified unifier, is empty for that
reason.

**Behaviour statements.** A correctness statement says what a reply means; it does not say which
of the correct replies an export gives. Where that matters, because the product requires the
bytes Maude prints, a behaviour statement pins the whole reply to a frozen reference:

```lean
theorem theoryMaudeUnify_behaviour {poll : Unit → Bool} (quiet : poll () = false)
    (flags free ac ranks fuel ns es) :
    Executable.theoryMaudeUnify poll flags free ac ranks fuel ns es =
      MaudeUnifyExport.Reference.run flags free ac ranks fuel ns es
```

The audit treats a theorem of the proof root as a behaviour statement exactly when its name ends in
`_behaviour`, and then requires this shape: the binders are the export's arguments, the
optional hypothesis `poll () = false` on the binder `poll : Unit → Bool` and nothing else; the
left side applies the export to exactly those binders, in order; the right side applies a
definition with a `Reference` component in its name to exactly the same binders without `poll`,
in order. No other constant may occur, so the statement cannot narrow the inputs it pins or
route them through a helper. The export must already have a correctness statement. The statement
itself is pinned in `ExportManifest.txt` like every other. Its reference closure, the
definitions the reference depends on that are not specification constants (for the unifier the
port of Maude's algorithm, 305 constants; for the variants the generator of Maude's listings on top
of it, 1,420; 1,436 together), is not added to `SpecManifest.txt`, which stays what a
human reads as the specification. It is recorded in `BehaviourManifest.txt`, each constant with
the fingerprint `SpecManifest.txt` would give it, and each behaviour statement with its reference
and the size of its closure. A reference may not depend on an export or a type-only constant,
whose bodies are not followed. A statement of the shape that is not named as a behaviour
statement is an ordinary one, and its reference then has to be in `SpecManifest.txt`.

Reference code is frozen: an edit to any recorded definition fails the audit until an owner
regenerates `BehaviourManifest.txt` (`lake env lean --run Tests/ExportAudit.lean
--generate-behaviour > BehaviourManifest.txt`), a reviewed change of what the export replies.
The three manifests are regenerated by `--generate` (`ExportManifest.txt`), `--generate-spec`
(`SpecManifest.txt`) and `--generate-behaviour`.

### The typed API

[`TamarinAlgebra/Api.lean`](TamarinAlgebra/Api.lean) calls six contract exports on terms written
as Lean values, for a Lean user rather than for Rust: `unify` (`tamarin_theory_unify`), `matchTerms`
(`tamarin_theory_match`), `certify` (`tamarin_theory_certify`), `reduce` (`tamarin_theory_reduce`),
`variants` (`tamarin_theory_maude_variants`, then `reduce` for the values) and `variantsCheck`
(`tamarin_theory_variant_check` on a family the caller gives, then `reduce` for the values). Each encodes its
arguments as the rows of `Spec/Wire/Theory.lean`, calls the export with a `poll` that never says
stop and decodes the reply with the decoders of `Spec/Wire/`. `variants` passes Maude's ranks of
the theory's module as tamarin-rs computes them (`maudeRanks`): the search folds variants only
when the ranks order terms totally. Fuel 100 suffices for the protocol rules of
`Tests/ApiRuleVariants.lean`, Diffie–Hellman and bilinear pairing included (Joux's rule, 160
variants, in about 1 s compiled); tamarin-rs passes 1024; with fuel 12 the search gives up on
`[exp(x, y)]`. Its statements, in the section "Typed
API" of the proof root, say what an answer means about the denotations of the inputs and outputs;
`Tests/ApiExample.lean` runs them, and `Tests/ApiRuleVariants.lean` (`lake exe api-rule-variants`) runs `variants`
compiled on the terms of protocol rules, with a time bound for each.

- **Meaning.** A term is a variable or a name (identifier and sort) or an application of an
  `Api.Symbol` (the builtins by name, `user i`, `userAC j`). It denotes a term of
  `Api.Theory.Sig T`, which is `TableAmbient.sig` of the declarations of the theory without names:
  the declared symbols and every name as an ambient name. An application is built by
  `SessionWire.app` from the symbol's wire code (`Symbol.code`), so `.exp` means the symbol `exp` of
  `Spec/Wire/Theory.lean`. `Theory.equations` are the builtin rules (`builtinEquations`), lifted,
  followed by the user rules: the denotations of the table `Theory.builtinRules`, then the user
  rules (`Api.equations_builtinRules`, below). A substitution is a list of bindings (`Api.Subst`) and denotes every
  substitution with those images (`Theory.Denotes`); a variant adds its values
  (`Theory.DenotesVariant`).
- **Proofs.** Each statement is proved from the statements of the exports it calls, which its
  proof names, and the lemmas of `TamarinAlgebra/Api/`: encoded terms decode to their denotations
  (`Rows.lean`), decoded replies read back to terms that denote them (`Denote.lean`). Unification
  and matching answer over the names of the query; their `_ambient` statements carry the answers
  to every name, and a renaming of names (`Atoms.lean`) carries them to `Api.Theory.Sig`. Reduction
  and variants need no renaming: the table of a theory without names in its rules decodes over
  exactly the declarations of the theory. The family of `tamarin_theory_maude_variants` has no
  values; `variants` reduces each instance of the query, and a variant reply stays one with those
  values (`variantReply_values`). `variantsCheck` writes the query and the terms of the family in
  one block of rows (`familyTerms`), the query first, so the check reads the query at the roots of
  its own rows (`checkInput_query`); its answer is read like that of `variants`, and
  `Api.variantsCheck_correct` has the conclusion of `Api.variants_correct`.
- **Certification and freshness.** On well-formed inputs, both typed variant operations
  require `certify T fuel = .accepted` before the variant call. The same numerical budget applies
  separately to certification and search. An answer supplies this premise through
  `Api.variants_certified` or `Api.variantsCheck_certified`. The empty avoidance list in
  `VariantReply` leaves freshness against an enclosing context to the caller. Rename auxiliary
  variables consistently in all images and values of each member, including an identity row
  with a generated name such as `2^63`.
- **Checking a family.** `variantsCheck T ts family fuel` is the entry point for a proof that
  must not trust the generator: compute the family by any untrusted means, for instance with the
  compiled `variants` (`#eval`, then keep the `subst` of each row), write it into the proof as a
  literal `List Subst`, and prove `variantsCheck T ts family fuel = .answer rows`, or only
  `(variantsCheck T ts family fuel matches .answer _) = true`. A substitution sends a variable
  without a binding to itself, so `[]` is the identity; a binding of a variable outside `ts` is
  checked but plays no part, and each row of the answer lists the bindings of the variables of
  `ts` (once each, in order of first occurrence) and the values. `.gaveUp` when the check rejects
  the family (not complete, a member that is not a variant, an image of the wrong sort) or does
  not decide it within `fuel`: no claim either way.
- **Discharging a family.** There are two routes; a client that imports
  `TamarinAlgebra.Contract` only has both, `Api.variantsCheckK` and `Api.variantsCheckK_eq`
  included (`TamarinAlgebra/Api/Kernel.lean`, outside the contract).

  ```lean
  -- In the kernel: pairing, encryption, small xor rules.
  example : variantsCheck T ts family 100 = .answer rows := by
    rw [← variantsCheckK_eq]
    decide +kernel

  -- Compiled: Diffie–Hellman and bilinear-pairing families.
  example : variantsCheck T ts family 100 = .answer rows := by
    native_decide
  ```

  When the call sits inside a definition of the client (under a `match` or a binder), `rw` does
  not find it: unfold the definition and rewrite with `simp only [← variantsCheckK_eq]`.
  `variantsCheckK` computes the reply of `variantsCheck` in less time and memory in the kernel;
  the proof depends on `propext`, `Classical.choice` and `Quot.sound` only. `native_decide`
  evaluates the call with Lean's interpreter (the library's code is not compiled into `lean`;
  `precompileModules` on a client library that imports `TamarinAlgebra.Contract` does not build
  on Lean 4.36 or 4.37.0-rc1: Lake reports a cycle between the shared libraries of `TamarinAlgebra` and
  `TamarinAlgebra.Runtime`), and the proof depends in addition on an axiom it adds for that
  theorem, `<theorem>._native.native_decide.ax_1_1`, which states the decided proposition: it
  trusts Lean's compiler and interpreter. `Tests/ApiNativeDecide.lean` checks the family of
  `[exp(x, y)]` that way and pins its axioms; the library itself has no `native_decide`, and its
  audit loads the library's modules, not the tests. Measured for a whole file that imports
  `TamarinAlgebra.Contract` and states the family, with fuel 100, on Lean 4.36 / 4.37.0-rc1 (the
  import alone takes 1.4 s and 1.9 GB / 0.9 s and 1.6 GB):

  | Query (members) | `decide +kernel` after the rewrite | `native_decide`, `matches .answer _` | `native_decide`, `= .answer rows` |
  | --- | --- | --- | --- |
  | `[x, y, x ⊕ y]` (7) | 12 s, 3.0 GB / 9 s, 2.8 GB; without the rewrite 19 s, 3.8 GB / 15 s, 3.6 GB | 1.5 s, 1.9 GB / 1.1 s, 1.6 GB | 1.6 s, 1.9 GB / 1.1 s, 1.6 GB |
  | `[exp(x, ~k)]` (7) | 30 s, 5.1 GB / 23 s, 4.8 GB | 1.5 s, 1.9 GB / 1.1 s, 1.6 GB | 1.6 s, 1.9 GB / 1.2 s, 1.6 GB |
  | `[exp(x, y)]` (48) | out of 12 GB after 97 s / 71 s | 4.3 s, 1.9 GB / 3.2 s, 1.6 GB | 4.6 s, 1.9 GB / 3.6 s, 1.7 GB |
  | NAXOS `Init_2` (105) | not tried | 7.1 s, 1.9 GB / 5.2 s, 1.7 GB | 9.6 s, 2.0 GB / 7.3 s, 1.8 GB |
  | Joux (160) | not tried | 22 s, 2.0 GB / 18 s, 1.7 GB | 25 s, 2.1 GB / 20 s, 1.8 GB |

  The kernel route does not reach Diffie–Hellman or bilinear-pairing families of tens of
  members; making it faster is open. The compiled `variantsCheck` takes 0.17 s, 0.27 s and 1.2 s
  on the last three (`lake exe api-rule-variants`): the interpreter is about 15 times slower.
- **The identity variant.** `variants` renames every variable of a family, the identity variant's
  too (`⟨[(x, .var (2^63) .msg)], …⟩`). On a certified theory some row covers the identity: its
  substitution sends the variables of the query to distinct variables of the same sorts (`ρ`), its
  values denote normal forms of the query renamed by `ρ`, and a substitution that undoes `ρ` turns
  them into the normal forms of the query, modulo B. `identity_row`
  (`TamarinAlgebra/Api/Identity.lean`, a lemma, not a statement of the contract) proves it of any
  rows with the conclusion of `variants_correct`, so of the answers of `variantsCheck` too; there
  it is simpler to put `[]` in the family, whose row then reads `(v, .var v)` for each variable
  `v`.
- **Normal forms exist.** `MaudeOperations.CanonicalPresentation.exists_reply`: on a canonical
  presentation (`certify_sound`) every term has a reduction reply, a normal form unique modulo B,
  whether or not `reduce` computes it within its fuel.
- **The builtin rules as data.** `Theory.builtinRules T` lists the rules of the enabled builtins
  as triples `(lhs, rhs, extension)` of `Api.Term`, and `Api.equations_builtinRules` says that
  `T.equations` is the denotation of that table without the marks, followed by the user rules.
  The decoder keeps its own copy (`Spec/Wire/Theory.lean`, specification constants pinned in
  `SpecManifest.txt`); the theorem ties the two together. The variable numbering of the table (`x1`, `x2`, `x3` are
  `.var 1 .msg`, `.var 2 .msg`, `.var 3 .msg`), the argument order and the order of the rules
  are part of the interface (`Tests/BuiltinRules.lean` prints each table). A client with its own
  list of rules need not adopt them: `Theory.rulesAgree` compares the list with the table modulo
  B (below). Multisets, natural
  numbers and user AC symbols add no rules: the rules of a user AC symbol, a unit and its
  extension included, are user rules.
- **Extension rules.** The marked rules are Diffie–Hellman rules 6, 9 and 11 and exclusive-or rule
  1; the bilinear-pairing rules are not marked (`pmult` is free; `em` is commutative, so
  `em(pmult(x2, x3), x1)` is the same rule modulo B). Each marked rule is the AC extension
  `f(a, f(b, c)) → f(r, c)` of an unmarked rule `f(a, b) → r`: Diffie–Hellman 6 of 7, 9 of 10,
  11 of 12, exclusive or 1 of 0; Diffie–Hellman 6 and exclusive or 1 then drop the unit with rule
  8 (`mult(x1, one) → x1`) or 2 (`xor(x1, zero) → x1`). `StepModulo` rewrites a subterm of any
  rearrangement modulo B, so it rewrites any part of an AC product: every instance of the left
  side of a marked rule has a rewrite by the unmarked rule and reduces to the same instance of
  its right side in one or two steps. Such a rule changes neither `Reduces` nor `Normal`
  (`StatedRules.redundant_rule`), so the stated equations (`Theory.statedRules`: the unmarked
  builtin rules, then the user rules) denote a part `E` of the rules `R` of the theory such that
  every table between `E` and `R` has the `Reduces` and the `Normal` of `R` (`Api.equations_stated`;
  both are lemmas of `TamarinAlgebra/Api/Stated.lean`, not statements of the contract).
  `Api.equations_stated_canonical` draws the consequences for such a table
  `E'`: `ReductionReply`, `VariantReply` and `FiniteVariantProperty` are the same for `E'` as for
  `R` (they mention the root only through `Reduces` and `Normal`), and range restriction and
  `CanonicalPresentation` carry over from `R` to `E'` (the steps of `E'` are steps of `R`), so
  the conclusions of `certify_sound`, `reduce_correct` and `variants_correct` hold of the stated
  equations. Convertibility (the equivalence closure of `Reduces`) is the same too. `StepModulo`
  is not (an extension rule is one step where the stated equations may take two), so `Within`
  and the fuel of `reduce` are about `R`.
- **Your own list of rules.** `T.rulesAgree L` checks a list `L : List (Term × Term)` against the
  rules of `T` modulo B, with the matcher: every rule of `L` is an instance of a rule of
  `Theory.equations` (one substitution for both sides, `Theory.instanceOf`; marked rules
  included), and every stated equation is an instance of a rule of `L`. `Api.rulesAgree_canonical`
  then gives the table `P` of `L` (`T.problem L = some P`, rule by rule the list) with the
  `Reduces`, `Normal`, `ReductionReply`, `VariantReply` and `FiniteVariantProperty` of the rules
  `R` of the theory, and carries range restriction and `CanonicalPresentation` from `R` to `P`; with
  `certify_sound` that is what a client reads of its own rules, in its own variable numbering,
  argument order of C and AC symbols and association of AC products, with or without the extension
  rules, with duplicates or with instances of rules added. Use it instead of writing the rules in
  the library's numbering. A rule of `L` that is a consequence of the rules but not an instance of
  one (`exp(exp(x0, x1), inv(x1)) → x0`) is rejected, and so is a list that states a rule only for
  a narrower sort or a more specific left side, or that misses a stated equation (the empty list
  for a theory with rules). The check speaks of `Reduces` and `Normal`, not of `StepModulo`: a step
  of `P` is a step of `R`, not conversely, so `Within` and the fuel of `reduce` stay about `R`. It
  evaluates in the kernel: `decide +kernel` proves `rulesAgree` in under a second for exclusive or,
  in about 3 s for Diffie–Hellman's stated equations, 7–8 s for its 13 rules in a numbering from
  `x0`, and 9–10 s for those with the bilinear-pairing rules (`Tests/BuiltinRules.lean`; one
  matcher call costs 0.1–0.4 s in the kernel, and `instanceOf` calls it only when every symbol of
  each side of `r` occurs in that side of `p`).
- **Restrictions.** A rule may not contain a name (write a constant as a nullary user symbol). The
  matcher receives the identifiers of the bindable variables, so two pattern variables with one
  identifier, one bindable and one not, make `matchTerms` give up.
- **When an operation gives up.** `.gaveUp` claims nothing.

| Operation | `.gaveUp` |
| --- | --- |
| `unify` | The rows do not fit in words (`encodable`: identifiers below `2^64`, fewer than `2^64` rows), or a member of the complete family adds more than `2^64 - bound` variables (`TotalUnifyWire.Packet.Overflows`, `theoryUnify_correct`). Never for equations without a solution that fit (`Api.unify_unsatisfiable`). |
| `matchTerms` | The rows do not fit, or the bindable variables cannot be told apart by identifier (`bindableIds`). Otherwise never (`Api.matchTerms_answers`). |
| `certify` | `certify` replies a `CertifyVerdict`, not a `Reply`. `.rejected` and `.outOfBudget` claim nothing about the rules; where the certifier must accept is `theoryCertify_subterm` and `theoryCertify_builtin` on the table of the theory. `.rejected` holds at every larger budget and no budget accepts (`Api.certify_rejected`, `Api.certify_rejected_mono`); `.outOfBudget` may turn into either with a larger budget. `certifyReport` says why (below). |
| `reduce` | The rows of the call do not fit after those of the table (`Theory.callFits`), or, on a certified theory, `fuel` does not bound every rewrite path from the term (`Api.reduce_complete`). |
| `variants` | Certification at this fuel did not accept, the rows do not fit, the export gives up (fuel or work, rules that are not AC-coherent, a kind-level product, a structural check: limited by no statement, `theoryMaudeVariants_behaviour`); its family does not fit in words; or `reduce` gives up on a value. |
| `variantsCheck` | Certification at this fuel did not accept, the rows of the query and the family do not fit; the check rejects the family or replies that a term it has to normalize has a rewrite path of `fuel` steps (it runs without a work limit; where it must decide is `theoryVariantCheck_complete` on the table of the theory); or `reduce` gives up on a value. |

- **The budget.** `certify` runs the row check of the certifier (the rules that no recognised
  component claims) in one work counter of `CertifiedTable.counter budget` units for each
  presentation it tries (`Core/Work.lean`). Each step charges the counter: a term a reduction
  visits, a unification of two left sides, a point of the variant search and its successors, a
  pair of variants compared. A run either ends with a verdict or runs out; a verdict does not
  depend on the counter (`Work.run_mono`), so acceptance is monotone in the budget
  (`Api.certify_mono`), and so is a rejection (`Api.certify_rejected_mono`). `certify` is
  `.accepted` when a presentation passes; otherwise `.outOfBudget` when a presentation passes
  every check but the row check and its row check ran out of the counter; otherwise `.rejected`.
  The verdict is read off the counter; neither the report below nor the refuter computes it.
  Reductions inside the certifier have no fuel of their own: their depth is
  one more than the weight rank of the term (`SymbolWeight.depth`), which bounds every path once
  the weight check has passed. Rules that a structural test settles without reduction or
  unification (`ConstructorRows.freeRow`), and rules a component claims, spend nothing, so the
  builtin theories and the subterm class are accepted at every budget.
- **Why `certify` refuses.** `certifyReport T budget` gives the verdict of `certify`
  (`Api.certifyReport_verdict`: `(certifyReport T budget).verdict = certify T budget`):
  `.accepted` exactly when `certify` accepts (`Api.certifyReport_accepted`); `.malformed rule` or
  `.tooLarge` when the theory is not well formed or does not fit, which `certify` rejects;
  `.outOfBudget check rule hint` exactly when `certify` is out of budget, the work counter of a row
  check having run out (`Api.certifyReport_outOfBudget`, `Api.certifyReport_outOfBudget_iff`,
  `Api.certifyReport_outOfBudget_exhausted`); and `.rejected check rule` when `certify` rejects
  (`Api.certifyReport_rejected`). `check` (`Api.CertifyCheck`) names the first check that failed
  and `rule` the index of the user rule it failed on. A second traversal of the certifier's checks
  computes them (`Rewrite/Tables/CertifiedTableReport.lean`, over `CertifiedTable.strategies`);
  the checks other than the row check read no budget, and a row check that ended with a verdict
  fails at every budget. A rejection whose first failure is the row check is reported
  `.rejected .confluence` when the refuter, run with the same budget, finds two normal forms of a
  left side. An out-of-budget report carries what the same refuter finds as `hint`: `some
  (.confluence, rule)` when it finds a left side with two normal forms, and then the table decodes
  and its rules are not a canonical presentation, as `theoryRefute_sound` says of the refuter, so
  no budget will certify the theory (`Api.certifyReport_outOfBudget_hint`); `none` says nothing
  either way. The hint is a diagnosis only, not part of the contract. The refuter changes which
  check a report names and its hint, never its verdict. These theorems are in
  `TamarinAlgebra/Api/Report.lean`, not in the proof root: pinning them would record the
  certifier's checks, and with them about 400 constants of implementation code that may change in
  place, in `SpecManifest.txt`.
- **Audit.** The operations are no exports. The statements of "Typed API" mention none,
  so `ExportManifest.txt` lists them under `other`; everything they depend on, down to the exports
  they call (followed by type only), is recorded in `SpecManifest.txt` by value, the operations
  included. Changing a definition of `TamarinAlgebra/Api.lean` that a statement reaches fails the
  audit until an owner regenerates the record. The section follows `end TamarinAlgebra`:
  `Tests/check_audit.py` assembles the other statements with the source text of the runtime and
  leaves out the typed API, which imports the compiled runtime; it checks instead that the
  definitions of the typed API are recorded, that the code behind the exports they call is not,
  and that an edited statement or definition of the typed API is rejected.
- **Lean versions.** The package pins Lean 4.36.0 (`lean-toolchain`). On Lean 4.37.0-rc1 it
  builds and every step of the CI job passes but the export audit (`Tests/ExportAudit.lean` and
  `Tests/check_audit.py`), which is defined on Lean 4.36 only: under 4.37.0-rc1 the modules add
  entries to three environment extensions outside its allowlist
  (`Lean.Meta.structuralRecArgPosExt`, `Lean.Meta.instanceExtension.moduleSummary`,
  `Lean.Meta.simpExtension.moduleSummary`), and 32 fingerprints recorded in `SpecManifest.txt`
  (2) and `BehaviourManifest.txt` (30) differ.
- **Not part of the runtime.** The modules of the typed API are imported by the proof root and the
  catalogue, not by `TamarinAlgebra.Runtime`, so the library Rust links does not contain them.
- **In the kernel.** `unify`, `matchTerms`, `reduce` and `certify` evaluate in the kernel: an
  equation such as `unify T eqs = .answer [...]` or `certify T 100 = .accepted` is proved by
  `decide +kernel`, without compiled code or `native_decide` (`Tests/KernelEval.lean`; it also
  scans what they reach for opaque constants and `WellFounded.fix`, a regression guard: the
  examples are the evidence). `Term`, `Variant` and `Reply`
  have a structural, lawful `BEq` and `DecidableEq` for that. The code they reach uses no hash map
  or set, `List.merge`/`List.mergeSort` or well-founded recursion on a measure other than one
  natural number in its logic; where the compiled code does, it is a `@[csimp]` replacement proved
  equal (`ForcedCoordinates.labels_eq_labelsFast`,
  `ColumnQuotient.representatives_eq_representativesFast`, `KernelList.merge_eq_mergeTR`,
  `KernelList.mergeSort_eq_mergeSortTR₂`). The variant check of the exports
  (`Executable.theoryVariantCheck`) evaluates too, on a family written as data, and so does
  `variantsCheck`, which calls it, within the limits of "Discharging a family" above (seven
  members in 12 to 30 s; not a family of 48); the generator behind `variants` does not (its memo
  tables are hash maps, and it sorts with `Array.qsort`).
  `decide +kernel` is the supported route; `cbv` stops at dependent matches on proof-carrying data.
  The kernel's time grows with the number of unifiers: the examples of `Tests/KernelEval.lean`
  take 0.1 to 6 s each under the default `maxHeartbeats`, the largest being `x + y + z = u + v`
  (25 unifiers); `x + y + z = u + a + b` (30) takes about 9 s, `x + y + z + w = u + v` (79) about
  24 s and `x + y + z = u + v + w` (265) about 100 s and 12 GB. For the kernel, `unify` lists
  `TotalUnifyWire.familySettled`, which is `family` with every variable of an answer rewritten
  from its evaluated identifier and sort before repeated answers are removed: the derived
  `DecidableEq Variable` casts its answer along the equality of the identifiers, the kernel checks
  that equality on the identifiers as they are written, and on the answers of
  `x + y + z = u + v` as the unifier writes them that check had not finished after 50 minutes.


#### What a client may rely on

A client that imports `TamarinAlgebra.Contract` should need nothing else. These are its interface:

- **The operations and their statements**, in the section "Typed API" of the proof root, pinned in
  `ExportManifest.txt`, with every definition they mention pinned in `SpecManifest.txt`.
- **The signature of a theory, its names, and equality modulo B.** A term of `Theory.Sig T` is read
  without the layout of that signature. Its free, commutative and AC symbols are written by the
  symbols `T.freeSym f`, `T.cSym f` and `T.acSym f`; `T.freeSymbols : List (Symbol × Nat)` (with
  the number of arguments), `T.cSymbols` and `T.acSymbols` list them as data, which evaluates in
  the kernel, so a client can iterate over them in a Boolean check. On a valid signature
  (`Api.certify_valid`: a certified theory has one) those lists are exactly the symbols of the
  three kinds (`Api.sig_symbols`), and no two symbols of `Theory.Sig T`, of one kind or two, are
  written alike (`Api.sig_injective`). Without natural numbers every symbol and argument has sort
  msg (`Api.sig_sorts`). The atoms are the names: `T.name id s` and `T.nameOf` are inverse,
  `T.name id s` has sort `s`, and the term `.name id s` denotes it (`Api.sig_names`).
  `T.equalModB x y` asks the matcher, with no variable bindable, whether `x` and `y` denote terms
  equal modulo B: `Api.matchTerms_equivB` says what a match answer means, and `Api.equalModB_iff`
  that, for denoting terms, `equalModB` is `true` exactly when the signature is valid, the rows of
  the two terms fit in words (`encodable`) and the denotations are `EquivB`; so it is never `false`
  on equal terms of a valid signature that fit. It evaluates in the kernel (`Tests/KernelEval.lean`).
  `T.equalModBChecked x y` preserves `.malformed` and `.gaveUp` so callers can distinguish
  them from a proved negative answer (`equalModBChecked_correct`).
- **The specification.** `Rewriting.ruleRoot`, `Step`, `StepModulo`, `Reduces`, `Normal`,
  `NormalForm`, `EquivB`, `Rewriting.Aligned`, `MaudeOperations.CanonicalPresentation` and its
  fields (`terminating`, `confluent`, `sortPreserving`), `ReductionReply`, `VariantReply`,
  `CompleteVariants` and `ReferenceReduction.Bound` (a definition of the specification despite its
  namespace) are definitions of `Spec/`, pinned in `SpecManifest.txt`. With them come lemmas of
  `Spec/`, proved and stated over those definitions only: `Term.mem_variables`; for `Aligned`
  (`Spec/Rewriting.lean`) `Aligned.length`, `mem_left`, `mem_right`, `mono`, `imp`, `of_forall`,
  `flip`, `comp`, `zip3`, `map_iff`, `append`, `split`, `mapM_iff` and `of_mapM`; for normal
  forms `Rewriting.normal_equiv` (normality is invariant modulo B), `normal_free_child`,
  `normal_comm_children`, `normal_ac_children`, `normal_reduces_equiv` (a reduction from a normal
  term is an equality modulo B), `normal_join_equiv` (two normal terms with a common reduct are
  equal modulo B) and `MaudeOperations.CanonicalPresentation.normal_equivB` (on a canonical
  presentation, two normal terms a term reduces to are equal modulo B). A lemma is not pinned by a
  manifest; it is kept with its name and statement, and a change to one is a change of the
  interface.

Everything else under `TamarinAlgebra` is implementation and may change in any release: the wire
layout behind `Theory.Sig` (`TotalUnifyWire.Symbol`, `decl`, `info`, `sortOf`, `Whole.Decl`, the
`Sum` of `TableAmbient.sig`, names as `Sum.inr (id, s)`), the reference procedures (for instance
`ReferenceMatching.equal`, whose statements are not pinned) and the lemmas of
`TamarinAlgebra/Api/` and the other implementation modules. The v0.3 names `Api.aligned_length`,
`Api.aligned_mem_left`, `Api.aligned_mem_right`, `Api.aligned_zip3`, `Api.mapM_aligned` and
`Api.aligned_mapM` remain as aliases of the lemmas above.

### Optimising a pinned export

`tamarin_theory_maude_unify` is pinned by `theoryMaudeUnify_behaviour` and
`tamarin_theory_maude_variants` by `theoryMaudeVariants_behaviour`. The code of either may be
replaced by anything that is proved to compute the same reply; nothing else about it needs
review. The steps below are for the unifier; for the variants the reference is
`TheoryMaudeVariants.Reference.run`, the export's code `Executable.theoryMaudeVariantsFor`, and
the private lemma `theoryMaudeVariants_quiet`.

- **Do not edit reference code**: `MaudeUnifyExport.Reference.run` and every constant listed in
  `BehaviourManifest.txt` (the port `TamarinAlgebra.MaudeUnify.*`, `MaudeUnifyExport.run`, `answer`,
  `slotOrder`, `packIn`, …). Do not edit `SpecManifest.txt` constants or any manifest either.
- **Add** faster definitions next to the reference, in a new or existing module, and prove them
  equal to it: either an equation for a whole reference function (`runFast = run`), after which
  the export's code (`Executable.maudeUnifyFor` in `TamarinAlgebra/Runtime.lean`) calls the fast one and
  the private lemma `maudeUnify_quiet` of `TamarinAlgebra/Contract.lean` is re-proved from the equation, or a
  `@[csimp]` equation `@f = @fFast` for one reference function `f`, which changes compiled code
  only and needs no other change. [`MaudeUnifyFast`](TamarinAlgebra/Maude/Unify/MaudeUnifyFast.lean) is an example
  of the first kind, [`MaudeVariantsFast`](TamarinAlgebra/Maude/Variants/MaudeVariantsFast.lean) (`run_eq_runFast`) of the
  second.
- **Keep** every theorem of `TamarinAlgebra/Contract.lean` stated as it is; only proofs may change.
- **The gate** is, from `lean/`: `lake build TamarinAlgebra.Contract TamarinAlgebra.Runtime TamarinAlgebra.Proposers`;
  `lake env lean --run Tests/ExportAudit.lean --sources . --unpinned TamarinAlgebra.Proposers`;
  `python3 Tests/check_audit.py`; `lake env leanchecker --fresh TamarinAlgebra.Contract`; and the remaining
  commands of [Verification and measurement](#verification-and-measurement). A change that passes
  it replies exactly what the reference replies, on every input.
- **A manifest diff** means the change is not an optimisation. No diff of any manifest: safe to
  merge once the gate passes. A diff of `BehaviourManifest.txt`: reference code changed, so the
  export now replies differently somewhere (other answers, another order, other names, or
  giving up elsewhere); this needs the owner's review and a corpus comparison with Maude. A diff
  of `ExportManifest.txt` or `SpecManifest.txt`: the contract changed; owner review.

**Reference changes since v0.2.** The diff of `BehaviourManifest.txt` from tag `v0.2` changes
how reference functions are written so that the kernel can evaluate them, not what they
compute. For each changed, added or removed entry, the theorem that shows the function
unchanged:

- `ACBasis.ForcedCoordinates.labels` finds the first coordinate of a key by a list search;
  its v0.2 body, through the hash map `origins`, is `labelsFast`, and
  `labels_eq_labelsFast` proves the two equal. `origins` left the closure: only
  `labelsFast`, a compiled replacement, calls it.
- `ACFeasibility.ColumnQuotient.collect` (with `collect._f`) and `representatives` keep the
  profiles seen in a list; their v0.2 bodies, with a hash set, are `collectFast` and
  `representativesFast` (`collectFast_eq`, `representatives_eq_representativesFast`).
- `KernelList.merge` and `KernelList.mergeSort` (with their `._unary`) are new: equal to
  `List.merge` and `List.mergeSort` (`KernelList.merge_eq`, `KernelList.mergeSort_eq`).
  `MaudeUnify.Dag.normAC`, `Dag.instArgs` and `MaudeUnify.normPicks` call them where they
  called the core functions, and are otherwise unchanged.
- `MaudeUnify.Dag.vars`, `Dag.eval`, `Dag.touched`, `Dag.inst` and `MaudeUnify.renameOut`
  gained `termination_by d => sizeOf d` and nothing else: `Tests/ReferenceTermination.lean`
  copies each v0.2 definition and proves it equal (`varsV02_eq`, `evalV02_eq`,
  `touchedV02_eq`, `instV02_eq`, `renameOutV02_eq`).
- `VariantCertificate.allJoined._f`: `allJoined` finds the entry of a choice by its shapes,
  where v0.2 compared their codes first. The two are equal on an index whose entries carry
  the codes of their shapes (`allJoinedV02_eq`, in the same test), and `factored`, the only
  caller, builds such an index (`factoredV02_eq`).

- `Term.instDecidableEq`, the equality of terms that reference code branches on, is
  `Term.syntaxEqK` where it was `Term.syntaxEq`: the same decision of `x = y` written without
  a cast along an equality of data, which the kernel reduces slowly (`syntaxEqK` compares a
  variable by its identifier and its sort, and the arguments of two free applications by
  position). A `Decidable` of one proposition has one value, so every function of the instance
  is unchanged, and `Term.syntaxEqK_eq` proves the two equal; the compiled code runs
  `syntaxEq`, now a compiled replacement outside the closure. With `syntaxEq` and
  `syntaxEq._f` left the ten eliminators of `Term` that only it used (`Term.var.elim`,
  `atom.elim`, `free.elim`, `comm.elim`, `ac.elim`, `ctorElim`, `ctorElimType`,
  `free.noConfusion`, `noConfusion`, `noConfusionType`); `syntaxEqK`, `syntaxEqK._f` and the
  two lemmas its proofs of equivalence use (`Variable.mk.injEq`, `Term.free_iff`) entered.

The closure sizes went from 309 and 1,425 to 305 and 1,420: the four `KernelList`
constants were added to both, `origins` left the second, and the change of the equality of
terms took eight from both.

What the tightening gave up, relative to the previous contract:

- `theory_certify` no longer has to accept what the reference classifier `CertifiedTable.admits`
  accepts. No semantic statement can replace that clause in full: termination, confluence and
  the finite variant property are undecidable, Maude does not check them and Tamarin assumes
  them. It has to accept the class of `theoryCertify_subterm` and every builtin-only table
  (`theoryCertify_builtin`).
- `checked_reduce` is no export. It followed every rewrite path and declined by a resource
  policy with no counterpart in the rewrite relation (a factorial charge per AC head against a
  fixed work limit), so its decline could not be limited. A session reduces along one path:
  `theory_reduce` on a table the certifier accepted, `theory_path_reduce` on any other, whose replies
  are all specified. What the caller loses: on a table the certifier did not accept, a reduct is
  proved irreducible and sort preserving but not unique, so the Rust backend counts every such
  reduction as assumed (it counted those the all-paths check settled as proved), and a raw
  session, which follows no path, reports the uncertified table. Proofs are unaffected: same
  verdicts and step counts. The procedure `CheckedReductionWire.run` and its specification stay
  in the library; no theorem of either proof root mentions it.
- `general_variants` is a proposer. Measured on the whole corpus, all 10,282 families of
  variants reached the prover through a Rust proposer and the checker and none through this
  export. The caller loses its two statements (`exportedGeneralVariants_malformed`, `_sound`):
  a folding family is used only if the checker accepts it, and one the checker does not decide
  fails the session where it used to count as assumed. The proposer was later removed with
  those statements, the clauses that forced a reply when the reference search
  `GeneralVariants.run` finishes and the corollaries for DH, constructor and subterm tables. The
  search `GeneralVariants.run` was removed afterwards, as nothing else used it.
- `checked_variants` is a proposer. It was kept as a contract export only for kind-level
  queries, on which the checker was exponential; it no longer is. Its family goes through the
  checker like every other, so the caller loses its two statements
  (`exportedCheckedVariants_malformed`, `_sound`) and a family the checker does not accept fails
  the session. The proposer was later removed with those statements, as was the folding proposer
  `fold_variants`: a query that the contract export of Maude's listings and the specialised
  solvers do not answer fails the session.
- `general_reduce` is no export. It followed every rewrite path to the given depth and listed
  every match of every rule at every step, so one call on a wide AC product allocated without
  limit (4.8 GB in 15 s on one test query) and nothing in its contract let a caller prevent
  that. Production never called it. The caller loses the only all-paths reducer whose declines
  were specified (`exportedGeneralReduce_correct`: 2 only on a conflict, 3 only while a path
  within the depth is unsettled). The reference procedure `GeneralReductionWire.run` and its
  specification stay in the library.

Known weak clauses:

- Total unification. `tamarin_theory_unify` may reply with the decline word `#[#[0]]` on a
  decodable query when some complete family has a variable identity or an arity outside 64 bits
  (`TotalUnifyWire.Packet.Correct.valid`). The clause names no search, so it only asks for a proof
  that such a family exists, and one exists for most solvable queries. Missing is a bound on the
  fresh identities of the installed unifier. With it `valid` becomes
  `(∃ answers, Decodes p (kernel ds ns es) answers ∧ (Outcome.complete answers).CorrectIn p []) ∨
  (kernel ds ns es = #[#[0]] ∧ ¬ Headroom p)`, where `Headroom p` speaks about the decoded
  identities only. This is the counterpart of Maude refusing a query whose variable names
  collide with its fresh ones (`unsafe variable name`, `src/Higher/unificationProblem.cc`).
  Until then the caller treats the decline word as a hard error, never as "no unifier", and
  `theoryUnify_unsatisfiable` rules it out for queries without solutions.
- Variant certificates: what limits status 3. The clause is exact in one direction
  (`Decision.exhausts`): a reply with status 3 at depth `n` and work limit `w` implies that some
  term in `VariantCertificate.Demand` has a rewrite path of at least `n` steps (stated with
  `CheckedReduction.Within`, as for `theory_reduce`), or that `w` is nonzero and below
  `Charge`, the number of positions that are not variables in the normal forms of the
  instantiated query, added up over the members (slots whose query term is a variable do not
  count). `Demand` is defined through the rewrite relation and subsumption modulo the declared
  laws alone. It holds the terms of the query, their instances by the members, and the values
  of the *most general narrowing successors* of the members. A successor of a member is an
  instance of it that keeps its images normal and takes one rewrite step in one value (the
  premise of `Folds`); it is most general when every successor of which it is an instance is an
  instance of it. No unifier, narrower or reducer is named, so an implementation is free in how
  it enumerates successors. `variantDemand_bounded` proves that the clause is not empty: on a
  range-restricted canonical presentation one depth bounds every rewrite path from every term
  of `Demand`. What the clause does not capture:
  - It is not an equivalence. The checker follows one rewrite path per term, so it can answer at
    a depth below the longest path of a term it normalizes, and it need not normalize a
    successor that is an instance of another one.
  - The depth is compared with the longest rewrite path, not with the shortest one or with the
    path a particular reducer takes, so the depth that `variantDemand_bounded` provides for a
    family can be above the depth at which the checker in fact answers. No bound is computed
    from the packet: 65536 suffices on the whole corpus.
  - To meet the clause the checker rereads the layer of a member whose scan the depth ended, and
    passes over a successor it could not normalize when that successor is an instance of one it
    normalized and found subsumed. This costs nothing unless the depth is exhausted.
  - Nothing bounds the time or the memory of a call. The work limit charges positions, not the
    cost of the unifications at a position, which can be exponential (below). The caller's
    `poll` and a bound on its questions stop such a call.
- Kind-level products in the variant checker. The narrowing layer set aside every sub-product
  of an AC product that holds a factor outside the sort of its operator: 2^k views of `k`
  factors (20 factors 5.4 s and 1.43 GB). It now sets aside sub-products of the factors outside
  the sort only (`ACSplits.asides`), so the number of views is 2^u in the number `u` of those
  factors and independent of the width: the identity family on 129 public names and one Node
  variable checks in milliseconds (Rust test `kind_level_product_check_is_not_exponential`). A
  product of many factors outside the sort is still exponential in their number. No well-sorted
  theory produces one, and such a call is stopped by `poll` like any other.
- Repeated variables in products. The check of a family whose members hold products with
  repeated variables can take far longer than Maude takes to list the family, and need not
  finish: `mult('c',x,x,x)` over Diffie-Hellman exponents, 8 variants, takes about 3.2 s in the
  checker where Maude lists the family in 0.3 s, and the 247 variants of
  `LIST(x*y, x*inv(y))` are not checked within 900 s (7.7 GB). The linear system is not the
  cause. The homogeneous solver works on the multiplicities and selects from the Hilbert basis,
  as Maude does, it lists the families Maude lists, and it takes 2% of the time of a
  unification. The cost is per selected answer. A selected answer whose child problem is a
  solved form gets its bindings read off directly (`solvedLeaf`, the counterpart of Maude's
  `buildSolution`). Any other child is handed to the general solver, which lists its
  subterms, purifies it, reconstructs a valuation and gives it sorts. Those passes are
  tabulated (`purifyTabled`, `reconstructOfTabled`, `solveRowsShared`, `excludedSplit`,
  `bannedAtRoot`, each a proved `@[csimp]` equation), a child without free or C subterms skips
  the search for rigid pairs (`refineProblemPlain`), and the checker tests a branch image that
  recurs up to the names of its variables once (`numberedRootsMemo`). Listing the 2982
  unifiers of `c*x*x*x = y*z*w` takes 1.5 billion instructions (about 0.23 s, Maude 0.20 s on
  the same machine). The variant check above gains nothing from the direct leaves: most of its
  leaves hold two definitions of one slot or a constructor cycle and take the general path. By
  call counts of that check, 60% of its time is the unifier (7144 leaves for 97
  unifications), 15% the normality tests of the images and 5% the tests of the 4931 successors
  it keeps. Such a call is interruptible: it returns within 0.1 s of a cancellation, and the
  Rust backend stops it after 2^26 questions.
- Reduction on a table `theory_certify` did not accept. `tamarin_theory_path_reduce` answers, with
  every reply specified, and claims no uniqueness, so the Rust backend counts its answers as
  assumed. Every family of variants on such a table is assumed as well.
- Running time. No statement bounds the time of a call. AC matching and unification are
  exponential in the worst case. `tamarin_theory_path_reduce` and `tamarin_theory_reduce` look for
  the first match of a rule, and that search can be exponential in the width of an AC product:
  `select(pair(f0+…+f63, hash(x)), other)` against a rule whose left side has a product of three
  variables gives no answer in 120 s, at a flat 15 MB. The depth argument bounds rewrite steps,
  not the search for one step. These two exports and the two unification exports can be
  interrupted (see Interruption above): the caller's cancellation and a bound on the number of
  questions one call may ask stop them. Measured on the runaway queries of the fuzzing
  campaign: the reducer returns 0.2 ms after the request and the unifier 54 ms after a
  request made at 0.3 s; a later request takes as long as releasing what the unifier had
  built takes (0.4 s for 0.8 GB). The questions are asked where those searches spend their
  time: the first-match search of the bag matcher, the selection of basis solutions and the
  construction of their answers in the homogeneous solver, the frontier and the children of a
  component search and the partition fallback. Nothing proves that every long loop asks.
  The variant checker is interruptible as well: it hands `poll` to every unification, matching
  and reduction it runs and asks before every member and every narrowing successor.
  So is the contract export of Maude's listings `tamarin_theory_maude_variants`, which takes a
  `poll` as well.
  Still uninterruptible: `theory_match` and `theory_match_exists` (a fuzzing run found a
  scoped match that ignores its cancellation), `theory_certify` and every other proposer.

The repository includes a GitHub ruleset for the default branch. Importing it in Settings →
Rules → Rulesets requires the GitHub Actions `lean-spec` check and code-owner approval for
changes to the contract, its two records, the audit, the ABI and their build configuration. Every
other file has no owner and can be changed under the gate alone; the ownership file says what the
gate does and does not enforce for them. GitHub reads CODEOWNERS from the base branch.
Install the workflow and ownership file when activating the ruleset. [Ruleset](../.github/rulesets/lean-spec.json) ·
[Ownership](../.github/CODEOWNERS) · [Mutation tests](Tests/check_audit.py)

## What crosses the Rust–Lean boundary

This section describes the packets of the exports. Where it describes the steps of the bounded
solvers (flat and sorted AC matching, operand and residual steps, factor checks, cancellation and
DH image tables), it describes steps of the retired specialised variant solvers. Their
proposer exports were removed with them, and the library code that only they ran was removed
later; no export runs those steps now. On
`proved-only`, the unification and matching requests that reach the backend go to
`tamarin_unpack_conjunction`, `tamarin_theory_unify`, `tamarin_theory_unify_exists`,
`tamarin_theory_unify_check`, `tamarin_theory_unify_checked`, `tamarin_theory_match` and
`tamarin_theory_match_exists` alone. On `native`, the Rust front ends of the Maude backend run
first, and the exports receive what that backend would have sent to Maude (for unification,
the equations its free unifier leaves over, whose family Rust composes with the free unifier;
they go to `tamarin_theory_maude_unify` first and to `tamarin_theory_unify` where it gives up).

For ordinary unification, Rust submits the conjunction.
It sends declarations for the symbols used in the query, a shared graph of numeric term rows, and
pairs of equation roots. A separate Lean kernel decodes Maude’s free TOP list wrappers for
both unification and directional matching. Equal shapes produce one conjunction over the
corresponding algebraic coordinates, including nested packs and repeated variables.
Unequal widths or a wrapper opposite an algebraic leaf give an empty answer family.
Tamarin’s variable sorts are all strictly below TOP, so a wrapper cannot be a variable
image. Every algebraic leaf must still belong to the module. The packet supports wrappers
at command coordinates; the general kernel can decline synthetic Rust terms with a wrapper
beneath an algebraic operator. [Packed command contract](TamarinAlgebra/Spec/Wire/Packets.lean)

One AC row holds references to all its children, including repeated occurrences. Lean checks arities, child sorts and backward references. The graph export decides
identity and closed clashes. For homogeneous AC queries, Lean counts occurrences in those same
equation roots and returns witness slots per variable per answer. Every reference to a shared
child contributes its full multiplicity. For residual worklist equations, Rust sends the column ID
of each operand occurrence and retains the corresponding terms locally. Lean validates and counts
the IDs. Rust reconciles every returned arm with the original operands and pending equations
before reporting a complete result.
Ordinary unification and its existence query send these roots to the total export, with no
bounded solver in front of it. The total export accepts arity-correct kind-level trees. It returns one numeric
row per input variable per answer, with term constructors in postfix order. Lean proves
that the family covers substitutions containing additional symbols from the caller’s
signature. The exhaustive search can be expensive for large answer families.
[Packet contract](TamarinAlgebra/Spec/Wire/Packets.lean) · [Signature extension](TamarinAlgebra/Spec/SignatureExtension.lean) · [Rust reader](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/lean_unification/whole/total.rs)

**Names of the range.** The variables in the range of an answer are numbered by the
unifier in the space of request rows, and the caller reads the range of an answer as fresh:
none of its variables may be one the caller holds. Rust decides nothing about them. It
sends `tamarin_name_unifiers` the label of every query variable (the identifier of its name
hint, and its index), the identifier and sort words of the query variables as the rows of an
arm list them, and for each arm the range variables in the order of first occurrence. The
reply holds a table for each arm that is kept, with a target for each range variable: a
label, or a row of the arm. Rust reads the reply of the unifier through the tables, as
`UnifierNames.apply` specifies: a variable token is the variable its label names, and a row
that binds a query variable to a variable whose target is that row is left out, so the
variable stays unbound. A variable without a target, a row target anywhere else, an arm that
lists other query variables than the tables do, or an arm without a table that has no
variable of the sort of natural numbers in a module with that sort has no reading, and is
an error. The reading is therefore safe whatever Rust told the export about the range.

By default a range variable gets the hint 0, which Rust spells `x`, and the least indices
the query does not use, moved up together so that the first is the least index above the
query. That is the numbering of the Maude reply decoder and keeps a range variable apart
from every variable the caller keeps below that bound. Rust can instead propose a label for
every range variable; it proposes the names the Maude backend composes, which carry the
name hints of query variables. The export takes a proposal when no two variables of an arm
get one target at one sort, where the label of a query variable of that sort means that
variable's row; otherwise the whole family gets the default names. For a family with one arm
the proposal can also come from Lean: `tamarin_propose_unifier_names`, a proposer, is told which
query variables each range variable is the whole image of and how often it occurs, and gives each
range variable the names the Maude backend composes from the unifier of its own free unifier ([Proposer](TamarinAlgebra/Runtime/Unify/UnifierSelfNames.lean)), and
`tamarin_lean_self_name_unifiers` in the C bridge passes that proposal to
`tamarin_name_unifiers` unchanged. The tables are therefore those of the contract export for
that proposal, and nothing is assumed about the proposer. Arms with a variable of
the sort of natural numbers get no table when the caller's module lacks that sort
([Sort restriction](TamarinAlgebra/Spec/Wire/UnifierNames.lean)).
[Tables and reading](TamarinAlgebra/Spec/Wire/UnifierNames.lean) · [Proof](TamarinAlgebra/Unify/Answers/UnifierNames.lean) · [Renaming preserves a complete family](TamarinAlgebra/Unify/Answers/CallerFreshening.lean) · [Packet tests](Tests/UnifierNames.lean)

The general matcher adds the IDs of bindable pattern variables to the same packet. It
returns literal subject-variable IDs on the right side of a binding. For reduction and
variants, Rust sends the ordered observation roots and both roots of every active equation.
The table packet declares the whole module's operators. The variant proof admits arbitrary
additional caller names of each sort; each returned image must use names Rust can recover.
The default checked variant fallback attempts four narrowing layers, charging the rule table, positions,
and AC choices before expansion. Both table fallbacks check preservation of declared sorts. It checks every pair of overlapping terminal rows,
including a row paired with an independently renamed copy of itself. A stopped search
returns status 2. A malformed packet has a separate failure status.
[Matching export](TamarinAlgebra/Wire/TotalMatchWire.lean) · [Table input](TamarinAlgebra/Spec/Wire/Packets.lean) ·
[Variant packing and name scope](TamarinAlgebra/Spec/Wire/Tables.lean)

For an operand query of 2–64 equations, Lean selected row indices (the proposer
`tamarin_operand_refine`, removed with the variant solvers) using the original
pairs of root IDs. It discards identities and keeps one occurrence of each remaining
equation up to symmetry. A second pass compares equalities inside a shared free or AC context
and selects the original rows. The residual solver repeats row selection when decomposition
exposes another duplicate. Variables occurring solely in discarded rows still get an
image in every answer. In one 23-equation GDH query, this exposes a three-factor
equation and its image under a shared context. All 20 unifiers agree with Maude up
to fresh naming.

Equations outside the matrix stay in the residual worklist. (The residual step described here was
retired with the superseded unification paths, and its proofs were removed later.) For a variable equation, Rust sends the selected variable’s ID, the opposite
root kind, the two root sorts and the opposite term’s variable IDs. Lean derives the occurs check
and chooses a sorted binding, identity or clash. For a rigid pair, Rust sends each root’s kind and symbol ID with its ordered
immediate-child IDs. Lean checks the two rows, including multiplicities, and selects identity,
clash, free decomposition, C alignment or AC cancellation. When cancellation and ordinary
bindings leave open AC equations, Rust batches equations at one head and calls the same
homogeneous solver through the operand export. It reserves names locally from the original query,
pending terms and accumulated bindings, including witnesses confined to another variable’s image.
[Worklist semantics](TamarinAlgebra/Unify/ResidualSearch.lean) ·
[Rust encoder](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/lean_unification/whole.rs) ·
[Fixed graph wire format](TamarinAlgebra/Runtime/Wire/Whole.lean) ·
[C bridge](../native/lean_unification.c)

Rust retains full term identities and concrete caller names. For witness-bearing answers, every
occurrence of a slot in an answer must receive the same fresh name. Distinct live slots must receive
distinct names of their declared sorts, disjoint from the caller’s scope. Rust may reorder C or AC
children after renaming. The projection theorem permits this reordering modulo B, requires exact
identity outside the original domain and allows identical projected answers to be returned once. Other answers can reuse
slot numbers. Rust’s substitution adapter checks that a uniform index shift fits, using gaps in the
caller’s scope when necessary. The whole-problem export takes no freshness argument.
[Caller freshening theorem](TamarinAlgebra/Unify/Answers/CallerFreshening.lean) ·
[Rust allocator](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/subst_vfresh.rs)

The factor check (formerly the proposer export `tamarin_check_factors`, removed with the variant
joins that called it) checked a factoring that Rust proposes: a
substitution θ and residual equations. Composing θ
with any residual solution must solve the original equations. Every original solution ρ must
also solve the residual and agree with ρ ∘ θ on every original variable. The checker, which
tested these properties on three root lists of one graph and replayed single bindings where
the original equations did not justify them directly, was removed later with its tests; the
factoring laws it relied on remain. Inside the
backend, ordinary unification on `proved-only` uses a Rust factoring only as a proposal that `tamarin_theory_unify_check` must accept, and `native`,
like the Maude backend, keeps the Rust free unifier in front of the proved one without checking
it. The solver's equation store runs the Rust free unifier first on every backend: on `maude`
and `native` it decides with it, and on `proved-only` it only proposes a split of the request,
which is kept where its compositions are the proved total unifier's family or
`tamarin_theory_unify_check` accepts them.
[Factoring laws](TamarinAlgebra/Unify/FactoredUnification.lean)

For completed homogeneous answers, Lean tags each row with its column and renumbers witness slots
in first-use order across all arms. Projection succeeds even for a complete clash (zero arms).
Rust assigns the ordinals unused local indices. On a factored path it composes the
residual answer with θ and writes one binding per original variable. This includes identities so
a variable shared with another image stays shared when the caller freshens that arm. Lean proves
that interpreting the tagged packet, composing and opening this table gives a complete set on
the original equations for any valid caller allocation. The proof allows AC factors in any order.
No export projects answers this way any more, and the code and proofs of this paragraph were
removed.

The Rust encoders and decoders, the caches, the C bridge, the
Lean toolchain and the algebra the solver of tamarin-rs settles in Rust before asking the backend
remain trusted.

CI compares proof runs against Maude because branch order and redundant instances can affect
Tamarin’s proof search even when two answer sets cover the same solutions.
[Reference encoding](TamarinAlgebra/Wire/TermEncoding.lean) ·
[Fresh substitution representation](TamarinAlgebra/Core/FreshSubstitution.lean) ·
[Proof comparisons](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/lean_unification.rs)

## Coverage and remaining work

| Operation | Native coverage today | Remaining completeness work |
| --- | --- | --- |
| Ordinary free/C/AC unification | Enumeration and existence queries go to the complete solver of `tamarin_theory_unify` and `tamarin_theory_unify_exists`, and `tamarin_name_unifiers` names the range. On `native` they go, after the Maude backend's Rust free unifier, to the port of Maude's unifier (`tamarin_theory_maude_unify`) first. Nested packed equations share one substitution. The solver accepts mixtures of free, commutative and AC heads, including kind-level inputs. | Check Rust representation and observable answer ordering across the protocol corpus. [Solver contract](TamarinAlgebra/Wire/TotalUnifyPacket.lean) |
| Directional matching | The complete matcher answers enumeration, existence and first-match queries, including caller-designated rigid variables. For source refinement every backend selects the least restored binding map, including on ambiguous matches. | [Matcher contract](TamarinAlgebra/Wire/TotalMatchPacket.lean) |
| Reduction | On a table the certifier accepted, `tamarin_theory_reduce` returns the unique normal form. On any other table, protocol sessions take the irreducible reduct of `tamarin_theory_path_reduce` and count it as assumed; raw sessions report the uncertified table. A finite stage suffices on every range-restricted, sort-preserving canonical table, including proper AC subproducts. | The packet must decode and the final numeric budget must cover the rewrite height. [Export and driver proofs](TamarinAlgebra/Contract.lean) |
| Variants | `tamarin_theory_maude_variants` lists Maude's family first; it is used without a check on native (on an uncertified table that rests on the author's premise that the equations are convergent, `CanonicalPresentation` in the statement), and on proved-only on a certified table. On proved-only on any other table its family is used only after `tamarin_theory_variant_check` accepted it; a rejected or undecided family fails the session, and so does a request the export does not answer. The checker alone does not establish confluence. Completeness and unique reconstruction require a certificate for that table or an independent proof of `CanonicalPresentation`. | The stages and bindings must fit the interface. Raw library sessions still offer certificate-only admission. [Export and driver proofs](TamarinAlgebra/Contract.lean) |

The all-paths reference reducer (`GeneralReductionWire.run`, a library procedure that no export
runs and no theorem of either proof root mentions; a regression test compares it with the
certified reducer) has its progress specified in terms of the rewrite relation. Once the
stage covers every path from this input and all reachable normal endpoints preserve its
sorts, it must return the unique normal form or report a conflict between inequivalent
normal forms. This obligation applies even when other terms in the module have divergent
rewrites. A replacement reducer may establish either outcome earlier.
[Progress specification](TamarinAlgebra/Spec/Wire/Packets.lean) · [Semantic depth bound](TamarinAlgebra/Spec/Rewriting.lean)

A table-wide certificate applies to every arity-correct input, including kind-level contexts. The
first admitted class defines nullary free symbols by ground terms built from constructors. Multiple
definitions of one symbol must agree modulo C/AC, every right side must preserve the declared sort,
and every active rule must qualify. The checked Rust path can encode declared nullary symbols in rules. It still
defers tables containing query-local literal names in rule buckets. [Class and normalizer](TamarinAlgebra/Rewrite/Tables/ConstantDefinitions.lean) · [Public regression](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/tests/proved_only_backend/checked_reduction.rs)

For destructor tables, every left side has a defined free head over constructor patterns.
All rules with the same head return a subterm at a common path through free constructors.
Patterns can test repeated variables or contain C/AC constructors. This admits pairing projections
and symmetric decryption. On an arity-correct but ill-sorted input the matcher still checks
the sorts of rule variables. [Table admission and reduction](TamarinAlgebra/Rewrite/Tables/DestructorTable.lean)

The reference search `GeneralVariants.run`, a library procedure with no export, accepted an
arbitrary range-restricted table, including user equations mixed with builtins, and reached a
complete family at a finite budget on a sort-preserving, terminating and confluent presentation
with the finite variant property modulo C/AC. Nothing used it, and it was removed.
[Table classifier](TamarinAlgebra/Rewrite/Tables/CertifiedTable.lean) · [Promotion contract](TamarinAlgebra/Spec/Wire/Tables.lean)

For a canonical table, it suffices to give each operator a bound on **one** normalization
path when its arguments are already normal. These bounds compose for the whole query,
including shared variables. In DH, well-sorted factors can cancel in groups. Factors of an
incompatible sort remain in the surrounding AC product. The mixed-table proof allows a
free or commutative rule to return a subterm, a ground expression that uses other equations,
or a constructor expression built from matched variables. For `decode(box(x)) → ok(x)`,
normal arguments give a normal image for `x`, and `ok` has no defining equation in the
combined table. The same proof covers nested free, commutative and AC result constructors.
Ground outputs may themselves reduce. The structural checker compares competing rules by
projection paths, normal ground outputs, or unification of the two patterns modulo C/AC.
When this criterion is inconclusive, Lean can compute a finite covering family of variants
for a single rule's left side in the entire table. Agreement on every overlap gives a unique
normal form for each normalized instance. The finite family also bounds the path to that
form. This works for defined calls in a result, such as `decode(box(x)) → check(x)`, and
for calls nested in a pattern, such as `inspect(check(x)) → x`. The search runs in the
certifier's work counter and gives up when the counter runs out. [Rule check](TamarinAlgebra/Rewrite/Tables/DefinedPatterns.lean) ·
[Uniform bound](TamarinAlgebra/Variants/OperatorVariantBounds.lean) · [Whole-table proof](TamarinAlgebra/Theory/PresentationComponents.lean)

For a user-declared AC symbol with the single law `join(x,e) → x`, Lean checks that `e`
is an irreducible message constant. Two normal message operands take at most one rewrite.
In a flattened product containing a Node, a unit can still cancel against a message
elsewhere in the product. With only the Node and the unit, neither factor can reduce.
[AC unit proof](TamarinAlgebra/Theory/UserAC.lean) · [Sort and subproduct tests](Tests/UserAC.lean)

For XOR, two normal operands need at most two rewrites at the XOR head. This bound
applies even when each contains many common factors, since the repeated variable can
capture their entire product. DH and XOR share a proof that isolates the message-sorted
factors. For example, `node ⊕ m ⊕ m` reduces to `node ⊕ zero` when `node` has sort
Node and `m` has sort Msg. The XOR checker accepts Fresh names and variables and
currently requires every declared operator to have an output sort other than Fresh.
Each component lists its equations and the heads it interprets. Lean checks all
inventories against the full table, including the other components and user equations.
For bilinear pairing, the point action uses the DH product bound and the commutative map
uses the DH power bound. A single component proof works for multiple maps sharing a
point action. The same rule matcher recognizes renamed equations for XOR and bilinear
pairing, and termination weights can be inferred from the oriented equations.
[Composition criterion](TamarinAlgebra/Theory/PresentationComponents.lean) · [Bilinear bounds](TamarinAlgebra/Theory/Bilinear/BilinearOperatorPaths.lean) ·
[Production packet](TamarinAlgebra/Wire/Fixtures/BilinearWireData.lean)

Arbitrary user extensions require a whole-table argument. For example, the two rules
`f(s(x)) → g(x)` and `g(x) → f(x)` each take at most one root step above normal arguments
in isolation. Together, reducing `f(sⁿ(a))` to `f(a)` consumes every occurrence of `s`.
The uniform path bound implied by any finite family fails on the single query `f(x)`.
Lean proves this failure, and the Maude probe requests only the first six variants.
[Tamarin's theory assumptions](https://github.com/tamarin-prover/tamarin-prover/blob/573a43953195d83e62fdbe32fc98253031bca60f/manual/src/004_cryptographic-messages.md#L129-L143) ·
[Counterexample](Tests/VariantCompositionLimit.lean) · [Bounded Maude probe](Tests/check_maude_operations.py)

**Retiring older paths.** The import graph shows no module as unused (see Layout above). Review
a module by its Rust caller, by the theorems that name it and by the tamarin-rs comments that
cite it. For each candidate entry point, run its public regressions with the specialized branch
bypassed and check completion, first-answer behavior, and Boolean or paged queries that avoid
materializing the full family. Preserve shared proof dependencies when retiring an entry point.

Ordinary unification and narrowing now use the same Lean sort check on the original terms.
The separate natural-sum sort-profile packet has been retired. `proved-only` preserves the empty
identity binding for reflexive kind-level sums. Independent unification components keep their
own solver so a conjunction with few answers can finish without enumerating partitions across
components. [Sort checks](TamarinAlgebra/Unify/NarrowingClash.lean) · [General packet regression](Tests/TotalUnifyPacket.lean) · [Public regressions](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/tests/proved_only_backend.rs)

A clash reported by a Rust free unifier was checked by the proposer export
`tamarin_factor_refutes`, removed with the variant joins that called it: Lean replays free decomposition, sort checks, variable elimination, and occurs checks on the
equations before factoring. A confirmed clash rules out solutions in the caller's full signature.
An inconclusive replay leaves the original equations open.
[Refutation contract](TamarinAlgebra/Unify/Total/TotalUnifyWire.lean) · [Unfactored Maude comparison](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/algebra_session/lean_unification_integration_tests.rs)

The atom case of `X + a = Y + b` took its completeness and freshness proof from the
general compound-offset theorem; that specialization had no remaining user and was removed.

**AC reference.** The homogeneous solver is total for any finite system of variable products
at one AC head when every variable has the operator’s sort. For arbitrary sorted operands,
the reference flattens and interns equal operands, then returns residual conjunctions whose
union preserves the original solutions and pending bindings.

The mixed reference interns subterms and merges equated roots. Competing free definitions
identify corresponding arguments. Competing C definitions branch on the two alignments.
For each AC operator, the homogeneous solver splits all its slot equations together. Each
child retains the other operators’ constraints and the observed slot values. The internal
one-sort signature also admits kind-level input terms. Projection restores source sorts and
caller freshness. A child whose equations, followed through the variables they bind, never
equate two different terms that are not variables is a solved form, as in Maude's
`buildSolution`: its one answer is read from the bindings and checked on the child's
equations, and only the other children are purified and reconstructed. [Purification](TamarinAlgebra/Unify/Mixed/MixedReconstruction.lean) · [AC frontier](TamarinAlgebra/Unify/Mixed/MixedComponentSearch.lean) · [Sort transfer](TamarinAlgebra/Unify/Mixed/MixedComponentEncoding.lean)

For `X + a = Y + b`, the reference returns the exact swap and the family with a common
nonempty remainder. A second AC operator can force two previously distinct sums to agree.
The solver then reruns the original equations with that equality. Each retry consumes one pair
of original subterms, so generated witnesses cannot trigger an unbounded chain of retries.
The regression `Y = X + a, Y + b = X + Z` recovers `Z = a + b` with `X` free.

If that search leaves a residual open, a finite fallback enumerates partitions of the original
slots. Every source solution induces one such partition by equality modulo B. Within it, each
AC operator supplies one simultaneous solution. A singleton local witness reconnects to its
original slot. Other witnesses stay private to their operator. The solver assembles the
definitions and checks each candidate on the original equations. Partition counts can grow
rapidly with the number of slots. [Partition proof](TamarinAlgebra/Unify/Mixed/MixedSlotPartitions.lean) · [Combination proof](TamarinAlgebra/Unify/Mixed/MixedCombination.lean)

CI requires the public entry point to return a complete, sorted family with caller-fresh
parameters for every input, including kind-level trees. An empty family proves that the
conjunction has no sorted unifier. [Mixed driver](TamarinAlgebra/Unify/Mixed/MixedUnification.lean) · [Coverage theorem (unpinned)](TamarinAlgebra/Proposers.lean) · [Executable cases](Tests/MixedUnification.lean)

[Sort refinement](TamarinAlgebra/Unify/Answers/UnifierSorts.lean) · [Maude sort assignment](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Higher/unificationProblem.cc#L306-L442) · [Homogeneous reference](TamarinAlgebra/AC/System/ACReference.lean) · [Source-level AC step](TamarinAlgebra/AC/System/ACReferenceBranch.lean) · [Maude dependency cycle](https://github.com/maude-lang/Maude/blob/eee00f5b0bea3a7da2b9e9f5bf1e83ce3cd1fa9f/src/ACU_Theory/ACU_UnificationSubproblem2.cc#L173-L210) · [Reopening same-head bindings](https://github.com/maude-lang/Maude/blob/eee00f5b0bea3a7da2b9e9f5bf1e83ce3cd1fa9f/src/ACU_Theory/ACU_UnificationSubproblem2.cc#L277-L343) · [Residual search contract](TamarinAlgebra/Unify/ResidualSearch.lean)

The matcher reads an AC subject as the bag of its flattened operands. Each rigid pattern
operand removes one subject operand, and the bindable variables of the same application
then share what is left, each receiving a nonempty sub-bag of its sort. Syntactically
identical operands are interchangeable, so each assignment is listed once. Requirements
on a shared variable are compared as branches are combined, and each surviving branch is
one answer without a second check on the equations. Ordinary equality modulo B is the
same procedure with no bindable variable. A variable that occurs `k` times in one
application chooses only among `⌊m / k⌋` of every `m` equal operands. Reduction matches a
left side against the same bag and keeps the operands it does not consume as the untouched
complement, just as Maude rewrites AC terms with extension, and lists each one-step result
once modulo B. A first-answer search with the same order backs the existence and
first-match entry points without listing the remaining answers. Kind-level narrowing splits
a product only to set unsorted factors aside. The variant folder checks bindings and values together before
dropping a subsumed row. The source-level probes exercise both the reference and Maude.
[Bag matcher proof](TamarinAlgebra/Match/BagMatching.lean) · [First-answer search](TamarinAlgebra/Match/BagSearch.lean) · [Bag matcher tests](Tests/BagMatching.lean) · [Single-path reduction on certified tables](TamarinAlgebra/Wire/CertifiedReductionWire.lean) · [AC partition proof](TamarinAlgebra/AC/System/ACSplits.lean) · [Maude AC equation application](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/ACU_Theory/ACU_Symbol.cc#L91-L112) · [Maude variant folding](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Higher/variantFolder.cc#L173-L217) · [Executable reference tests](Tests/ReferenceCommands.lean)

**Variant certificates.** A proposed family of variants is checked instead of searched for.
Each proposed substitution is completed with the normal forms of the instantiated query.
The family passes the closure test when every member is normal, some member subsumes the
normalized query, and every normalized one-step narrowing successor of a member is subsumed
by a member. On a canonical presentation such a family is a complete set of variants; the
proof runs the descent of the folding search inside the proposed family. The narrowing layer
uses the total unifier, so the cost of the test is one such layer per member. A product of
sorted factors is narrowed once as a whole: only unsorted factors are ever set aside. A slot
whose query term is a variable is not narrowed, since a step there makes the image of that
variable reducible. Subsumption first tries a substitution found by an unverified
left-to-right search, as Maude's folder matches one term after the other under one
substitution, and tests it with the proved equality; the complete matcher decides only when
no guess passes.

A family that is a product is not tested member by member. The slots of the query are split
into groups that share only variables every member sends to variables, each group gets the
members of distinct shape on its slots as representatives, and the closure test runs on the
representatives of each group alone. The family is accepted when, for every choice of one
representative per group, some member restricts on each group to a row that subsumes the
chosen representative, and the variables it shares between groups are images of keys common
to them. The instances found group by group then join into one. Four exponentiations with
seven variants each give 2401 members and one test on seven members per exponentiation. How the split is
chosen is not part of the proof; a family for which it fails takes the closure test on all
of its members.
[Checker and proof](TamarinAlgebra/Variants/Check/VariantCertificate.lean) · [Closure test](TamarinAlgebra/Variants/Check/VariantClosure.lean) · [Products](TamarinAlgebra/Variants/Check/VariantFactoring.lean) · [Guessed matching](TamarinAlgebra/Match/GuessedMatching.lean) · [Closed families and acceptance](TamarinAlgebra/Variants/Check/VariantClosed.lean) · [Wire contract](TamarinAlgebra/Wire/VariantCheckWire.lean) · [Decision contract](TamarinAlgebra/Wire/VariantDecisionWire.lean) · [Packet tests](Tests/CheckedCommandPackets.lean)

**Single-path reduction.** On a certified table one rewrite path determines the unique
normal form. The path is local: a rewrite at a node is taken before its arguments are
visited, a node is looked at again only when an argument changed, and matching never
restarts at the root of the whole term. A node rewritten after its arguments is rewritten
further only at its root; the outermost path then confirms the result in one traversal or
finishes it. The same path is available for a table that is only range restricted, with a
weaker guarantee: the reply is an irreducible reduct that keeps the sorts of the input,
and nothing says it is the only one.
[Local normalizer](TamarinAlgebra/Rewrite/ReferenceReduction.lean) · [Wire contracts](TamarinAlgebra/Wire/CertifiedReductionWire.lean)

**Reduction and variant references.** With an empty rule table, the total reducer returns
its input and the total variant generator returns the identity family for every tuple and
free/C/AC signature. The abstract pairing reducer is total, with rule-table correspondence
on well-sorted inputs. For nonempty tables, stable tuples and linked constructor checks give
complete variant replies on their proven domains. For any finite tuple, a proposed frontier can now be checked with a
verified reducer and a complete one-step narrowing procedure. The checker includes the seed,
requires a representative of every live successor, and replays every normal row. One witness
must preserve all untouched slots and input images. Rejection leaves the query unresolved.
This certificate checks individual concrete steps. The total reference follows Maude’s
separate strategy of normalizing the seed and newly narrowed tuples before comparing variants.
[Tuple closure proof](TamarinAlgebra/Variants/Narrowing/TupleNarrowingFrontier.lean) · [Certified checker](TamarinAlgebra/Variants/Check/ReferenceVariantFrontier.lean) · [Maude expansion and reduction](https://github.com/maude-lang/Maude/blob/7269fc720072a2cd8b7222736721ba26dd3752b2/src/Higher/variantSearch.cc#L397-L490)
[Reference instances](TamarinAlgebra/Maude/MaudeOperationRefinements.lean) · [Pairing table correspondence](TamarinAlgebra/Theory/Pairing/PairingRewriting.lean#L37) · [Export theorem (unpinned)](TamarinAlgebra/Proposers.lean)

**Termination of variant search.** A local narrower must prove that each branch replays one
rewrite and that some branch covers every concrete step exposed by specializing a symbolic term.
The driver carries all inputs and untouched tuple positions through the same branch substitution.
The sum of the concrete rewrite heights decreases after narrowing and normalizing. This proves
that every actual normal result has a representative at a finite depth. Applying this to a finite
covering family proves that a breadth-first layer will eventually be covered by earlier or current
rows. The reference tests subsumption at layer boundaries and permits redundant rows, as Tamarin’s
plain command does. It needs no depth bound or supplied set of expected answers.
A final renaming protects the caller’s scope across bindings and values. Root search
standardizes each rule apart and uses the total ordinary unifier. Positional narrowing
preserves untouched siblings, tuple values and input images under one shared substitution.
For a proper AC subproduct, the narrower can retain whole unsorted factors in their source
context and abstract the remaining sorted factors with a fresh variable. This covers kind-level
inputs as well as well-sorted products. [Position proof](TamarinAlgebra/Rewrite/Tables/TablePositions.lean) ·
[AC remainder proof](TamarinAlgebra/Variants/Narrowing/KindACNarrowing.lean) · [Four-command assembly](TamarinAlgebra/Variants/Narrowing/CompleteNarrowing.lean)
[Local root search](TamarinAlgebra/Variants/Narrowing/TableNarrowing.lean) · [Local obligations and command implementation](TamarinAlgebra/Variants/Narrowing/FoldingNarrowing.lean) · [Finite variant property to finite search](TamarinAlgebra/Variants/Check/VariantSaturation.lean) · [Breadth-first loop](TamarinAlgebra/Variants/Check/VariantLayers.lean) · [Rewrite heights](TamarinAlgebra/Rewrite/ReductionHeight.lean) · [Freshening](TamarinAlgebra/Variants/VariantFreshening.lean)

### Specification-generated coverage

Run the generated coverage test from the repository root.

```sh
cargo test --profile ci -p tamarin-term --features lean-unification --test spec_coverage -- --nocapture
```

Lean generates sorted terms through five syntax nodes for two signatures, plain AC with a
free hash and XOR with the same hash. The test exercises all four public operations,
including shared captures in conjunctions and packed variant observations. Lean marks
mandatory cases from constructor normality, incompatible matching heads and ground AC
multiset equality. CI fails if `proved-only` defers one of those cases or returns an answer
that contradicts the expectation. Every generated reduction, ordinary unification and match must complete.
The generated set has bounded term size and answer multiplicity. Separate regressions
exercise larger families. Matching three distinct variables against eight distinct AC factors
returns all 5,796 substitutions. With two variables and 64 distinct factors, existence
succeeds without collecting the exponentially large family.
[Public regressions](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/tests/proved_only_backend/paged_bag_matches.rs)

The test checks that wrapping a term in hash wraps its normal form in the same hash.
This follows from the [free constructor reduction theorem](TamarinAlgebra/Rewrite/Tables/ConstructorReduction.lean).
Packed queries consisting of ground or constructor-only slots in these two presentations must
admit the identity substitution. A ground slot may rewrite before its value is reconstructed.
This needs a unique normal value modulo C/AC for that slot (the Lean proof of that
observation, which nothing built used, was removed). Other slots may still constrain shared variables.
Flattened cancellation sums with constructor-only factors are mandatory throughout the
five-node grammar, including packed and hash-wrapped observations. Every original
request completes. Nine larger mandatory queries cross a hash boundary where an outer
operand may cancel the changing hash. Two wider shared-variable sums must also complete. The mixed pairing and cancellation
presentation requires all 16 staged expressions to reduce and all 16 joint variant queries to complete.
Two larger mixed variants have 71 and 72 rows. A separate user-defined AC presentation
has 345 mandatory exact reductions, each also checked under a hash. The expected answer
comes from the multiplicities of two declared constants, public names and rigid variables.
All four open marker variant families are mandatory. They have 3, 7, 13 and 7 distinct
rows. For example, a normalized input `m = merge(a,c)` makes `merge(m,a)` reduce to
`merge(a,c)`. With only the bare marker equations Maude 3.5.1 omits this variant.
Adding the equivalent proper-subproduct equations makes Maude agree with the independent
multiplicity model and the native rows. This difference applies to the answers of the native
backends. [Variant comparisons](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/src/algebra_session/lean_variant_frontier_tests.rs)

The DH generator uses the expression language of the power proofs and Rust’s full builtin
DH signature. It exercises all four public operations, including both sides of seven DH
equations. Joint observations of two distinct stable factors on the same open exponent
give 14 variants. An observation with an independent exponent gives 12. Each count is
mandatory, and separate Maude comparisons check all input images and reduced values.
The product of two independent Msg variables has 47 variants. Their power `X^Y`,
the tower `(g^X)^Y` and the flat power `g^(X*Y)` each have 48. Observing
`(B^Y)^r` alongside `Y`, with independent Msg inputs and a Fresh exponent
`r`, yields all 160 Maude rows. The bilinear-pairing grammar exercises
the three rules at `pmult` and `emap`, with joint comparisons of bindings and
normal values. `proved-only` completes the unrestricted two-variable families for
both operations (47 and 48 Maude rows). All 47 bilinear variant queries are mandatory,
including a pairing of two point actions with 336 variants. The seventh presentation uses Nat-sorted variables and positive integer partitions across all four operations.
Every request in the current grammar, ordinary unifications and matches included, must complete.
The report prints the smallest deferred request per operation and compares it with Maude
when `MAUDE_PATH` is set.
The report counts syntactic requests in this bounded grammar. Protocol regressions
separately exercise ordering and proof search.
[Lean generator and expectations](Tests/NativeCoverage.lean) ·
[Public API check](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/tests/spec_coverage.rs)

### Native algorithms and protocol regressions

- **Source selection.** Upstream Haskell uses the first matcher Maude enumerates. Rust selects
  the lexicographically least complete binding map across all backends. Bindings occur in
  caller variable order, images use the caller's canonical C/AC term order, and identity
  bindings are explicit. This can select a different valid substitution from upstream when
  a source is ambiguous. Duplicating or reordering solutions preserves this choice.
  [Source selection](https://github.com/tamarin-prover/tamarin-prover/blob/573a43953195d83e62fdbe32fc98253031bca60f/lib/theory/src/Theory/Constraint/Solver/Sources.hs#L279)
- **Existence and enumeration.** Two captures against 64 distinct AC factors already give an
  exponential family. Boolean matching and unifiability have decision paths, so existence does
  not collect the family. Tests check the Boolean answer on the wide input and the entire family
  on smaller ones. No export returns matches in pages, and the page contract that nothing used was
  removed.
  [AC feasibility](TamarinAlgebra/AC/Feasibility/ACFeasibility.lean) · [Public matching tests](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/tests/proved_only_backend/paged_bag_matches.rs)
- **Shared variables.** An ordinary unifier must account for earlier bindings and residual equations
  together. For tuple variants such as `[fst(x), snd(x)]`, both values and the caller's image of
  `x` must share one substitution. Reopening witnesses and combining independent answer families
  can change which assignments survive. [Variant joins](TamarinAlgebra/Variants/Join/VariantJoinFamily.lean) · [Joint projection model](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/fixtures/native_joint_projections.spthy)
- **Theory-specific equations.** Cancellation requires the active equations and unit for the AC
  head. DH products use signed multiplicities, and bilinear variants reconstruct point and scalar
  values together. The public corpus exercises builtin and user-declared cancellation, received
  DH powers and bilinear pairing through theory closure, source refinement and proof search.
  [Protocol comparisons](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/lean_unification.rs)

For end-to-end changes, the CLI tests of the native backends run with a missing Maude executable and check
that an unsupported theory cannot publish a proof. The AC marker regression also checks the
reachable trace when Maude omits a variant. [CLI and verdict tests](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-prover/tests/native_backend.rs)

### Proposed cross-query reuse

Today each AC unification can reuse a numeric matrix packet across its own branches.
The packet disappears when the query finishes. Session-wide reuse is a later roadmap
item, pending measurement and design review.

1. **Measure the opportunity.** On GDH and the wider proof corpus, count repeated
   matrix inputs *between* queries, separately from hits within one query. Weight
   repetitions by measured kernel time and simulate byte limits. Compare the projected
   savings with lookup, copying and contention costs before choosing a cache size.
2. **Keep the solver pure.** Start with one bounded, in-memory cache per theory session
   for the homogeneous operand kernel. Key it by its full numeric input (width and ordered
   occurrence rows). Store completed, immutable packets of column tags and witness
   ordinals, including a completed empty family. Rebuild all terms and fresh names in
   the current caller. Only publish a packet after a successful complete return.
3. **Prove the invariant.** For every stored entry `(k, p)`, the linked pure kernel on
   `k` returns exactly `some p`. Prove that lookup, insertion and eviction preserve
   this property, and that a hit reproduces the packet, arm order and caller-visible
   result. Keep the existing query-local accounting. Charge a session-cache hit just
   as the corresponding local miss would have been charged, and check cancellation on hits. For the same inputs, work budget
   and cancellation observations, the result must be independent of cache history.
4. **Check the adapter.** Own the shared packet bytes in Rust and compare full keys
   on collisions. Run misses outside the cache lock. Concurrent insertions for one
   key must yield the same packet. Test cold, warm, evicted and concurrent runs with
   different caller scopes, cancellation and tight budgets. Compare whole-proof time,
   memory, verdicts and branch order before enabling reuse.

## Verification and measurement

From this directory, these commands recheck the compiled proofs, run the whole-query examples and
exercise the fixed contract against incorrect candidates.

```sh
lake build TamarinAlgebra.Contract TamarinAlgebra.Runtime
lake build TamarinAlgebra.Proposers
lake env leanchecker --fresh TamarinAlgebra.Contract
lake env lean --run Tests/ExportAudit.lean --sources . --unpinned TamarinAlgebra.Proposers
lake env lean Tests/ACRowElimination.lean
lake env lean Tests/FactoredUnification.lean
lake env lean Tests/ACProbes.lean
lake env lean Tests/StableDH.lean
lake env lean Tests/DHProductUnique.lean
lake env lean Tests/VariantJoin.lean
lake env lean Tests/Theory.lean
python3 Tests/check_audit.py
```

CI checks variable capture, missing branches, malformed packets, interruption and
counterexamples involving rewrite rules. [Specification audit](Tests/ExistingSpecAudit.lean) ·
[Full CI commands](../.github/workflows/ci.yml)

From the repository root, the first command tests native operations without a Maude binary. The
remaining commands use Maude as an oracle. Set `MAUDE_PATH` to its executable when needed.

```sh
cargo test --profile ci -p tamarin-term --test proved_only_backend
cargo test --profile ci -p tamarin-term --features lean-unification --lib native_oracle_
cargo test --profile ci -p tamarin-prover --features lean-unification --test lean_unification --test native_backend
```

For performance work, unset the oracle switches (`TAM_RS_VERIFY_*`), then run the flat AC
benchmark. It compares the proved unifier of `proved-only` with the memoized Maude path, checks
answers against Maude and reports cold and warm query times including dispatch, encoding and
conversion.

```sh
cargo run --profile ci -p tamarin-term --features lean-unification --example lean_unification_bench -- 1000
```

The measurements below were taken on earlier revisions, on the backend then called native-only
(now `proved-only`), and CI does not repeat them. A separate measurement used the same
32 distinct factors on both sides of one equation, with 500 calls per run and seven alternating
warmed runs in the optimized `ci` profile. Compact AC rows reduced the packet from 228 to 138
words, median Rust encoding from 9.94 to 7.17 µs, C input copying from 1.50 to 0.89 µs, and the
complete kernel call including encoding from 184 to 65 µs. Full native-only proof output matched
on `counter`, `xor` and `NumberSubtermTests`, with median elapsed times moving by less than 3%.
[Benchmark source](https://github.com/kmilner/tamarin-rs/blob/native-maude-backend/crates/tamarin-term/examples/lean_unification_bench.rs)

An earlier revision of this file reported 4.12 s native-only against 3.43 s with Maude
for the full `ake/dh/NAXOS_eCK_PFS` proof. A November 2026 audit did not reproduce that
figure at this revision or at `ef88e27`: with one worker, native-only took 21.1 s and
Maude 2.67 s, and both found the same trace.

The same audit proved the 451 example theories with one worker and a 300 s limit.
Maude finished 448 and native-only finished 429 of those; the other
19 were 18 timeouts and one memory abort (`ake/dh/UM_one_pass_attack`, in the reference
matcher). No verdict differed on a theory both backends finished, apart from the
`native_ac_marker_trace` fixture, where Maude omits AC coherence completion. Free and
subterm-convergent theories ran at 0.4× to 1.4× of Maude's CPU time. Proof search over
DH, bilinear pairing and XOR ran 2.6× to 9.4× slower (CRxor 2.6×, wireguard 4.5×,
CH07 5.6×, NAXOS 7.9×, Joux 9.4×), and 28 theories that take Maude at least 1 s were
more than twice as slow. Native-only is therefore not yet a replacement for Maude on
those theories. The per-query measurements below are narrower than these end-to-end runs.

On `experiments/A-GDH2`, generating the closed theory took a median of 1.15 s
native-only and 15.09 s with Maude across three fresh, single-worker runs per backend
after warm-up on the final build, during local verification. This measures rule variants
and theory closure, before source saturation.

For the 47 variants of `[X*Y, X]` under DH, the native median was 414 ms and the
Maude median was 275 ms. Five alternating fresh-handle measurements followed one
warm-up per backend in the optimized `ci` profile. Timing covered the public variants
call, excluding handle startup and the independent answer comparison.

On the captured 16-equation GDH query, native unification took about 0.35 s after
context selection and query-local packet reuse, down from 3.52 s with the initial
owner split. Maude took about 7 ms. These are medians of three calls per backend in
the optimized `ci` profile with a fresh handle per call, excluding handle startup.

On `sp14/GDH`, source precomputation took 1.25 s native-only and 1.32 s with Maude
(medians of seven alternating fresh single-worker runs after warm-up). The ranges
overlapped at 1.21–1.68 s and 1.20–1.60 s respectively.

The flat AC matcher prunes assignments using the minimum remaining number of subject
positions, weighted by variable multiplicity. On five supported matching workloads,
the compiled Lean kernel ran 2.27× to 14.14× faster than the previous candidate.
These are medians of seven 16-query batches, including packet conversion and excluding
Rust and FFI. The matcher was a proposer of the retired variant solvers and was removed with them.
