# tamarin-algebra

A proved replacement for the Maude subprocess of the [Tamarin prover](https://tamarin-prover.com). It answers the equational questions Tamarin asks while it searches for a proof: unification, matching, reduction to normal form and variant computation, modulo associativity and commutativity, for Diffie-Hellman, bilinear pairing, XOR, multisets and user-defined equations.

The solvers are written in [Lean 4](https://lean-lang.org). Each function the prover calls comes with theorems, checked by Lean's kernel, that say what its reply means. The Rust prover [tamarin-rs](https://github.com/kmilner/tamarin-rs) links the compiled solvers into its own process, so it needs no Maude binary.

## Scope

This covers the part of Maude that Tamarin uses, not Maude in general: terms over free, commutative (C) and associative-commutative (AC) operators without identity elements; unification and matching modulo those axioms; and reduction and variants for the convergent theories Tamarin emits, which are the builtins (Diffie-Hellman, bilinear pairing, XOR, multisets, natural numbers) together with the user's equations.

## The specification

[`lean/TamarinAlgebra/Spec.lean`](lean/TamarinAlgebra/Spec.lean) is the place to start: it imports the definitions under [`lean/TamarinAlgebra/Spec/`](lean/TamarinAlgebra/Spec/) in reading order and walks through them. [`lean/TamarinAlgebra/Contract.lean`](lean/TamarinAlgebra/Contract.lean) states, in those terms, what each exported function replies. Four definitions carry most of the meaning. They are quoted here verbatim from the source, and CI checks that they still are ([`lean/Tests/check_readme_spec.py`](lean/Tests/check_readme_spec.py)).

**Unification.** A list of substitutions answers a problem (a conjunction of equations) when every member solves it modulo the axioms and every solution is an instance of a member, with one instantiation for all the problem's variables. From [`Spec/Unification.lean`](lean/TamarinAlgebra/Spec/Unification.lean):

```lean
/-- Every answer solves the whole conjunction with one substitution. -/
def Sound {sig : Signature} (p : Problem sig) (answers : List (Substitution sig)) : Prop :=
  ∀ σ ∈ answers, p.Solves σ

/-- Coverage includes nonground solutions, repeated variables, alien free
subterms, multiple AC/C symbols, and substitutions that narrow sorts.
The same δ must witness the factorization on ALL input variables. -/
def Covers {sig : Signature} (p : Problem sig) (answers : List (Substitution sig)) : Prop :=
  ∀ ρ : Substitution sig, p.Solves ρ →
    ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ

structure CompleteSet {sig : Signature} (p : Problem sig)
    (answers : List (Substitution sig)) : Prop where
  sound : Sound p answers
  covers : Covers p answers
```

**Matching.** The subject is rigid and only the variables the caller lets bind are bound; every match agrees with some answer on the pattern's variables. From [`Spec/Matching.lean`](lean/TamarinAlgebra/Spec/Matching.lean):

```lean
structure Complete (p : Problem sig) (bindable : Variable → Prop)
    (answers : List (Substitution sig)) : Prop where
  sound : ∀ σ ∈ answers, Matches p σ ∧ Scoped p bindable σ
  covers : ∀ ρ, Matches p ρ → Scoped p bindable ρ →
    ∃ σ ∈ answers, Substitution.AgreesOn (Observed p) ρ σ
```

**Reduction.** A reply is a normal form of the input, and every other normal form equals it modulo the axioms; on a certified table the rules form a canonical presentation. From [`Spec/MaudeOperations.lean`](lean/TamarinAlgebra/Spec/MaudeOperations.lean):

```lean
/-- Presentation properties required for arbitrary rewrite strategies on the
source terms. Pure B rearrangements do not count as steps for termination. -/
structure CanonicalPresentation (R : Root sig) : Prop where
  terminating : WellFounded (fun next current => StepModulo R current next)
  confluent : ∀ {t u v}, Reduces R t u → Reduces R t v →
    ∃ w, Reduces R u w ∧ Reduces R v w
  sortPreserving : ∀ {t u}, StepModulo R t u → ∀ k, HasSort t k → HasSort u k

/-- A reduction result usable independently of Maude's choice of rewrite
strategy. Reachability, irreducibility and preservation of sorts come from
NormalForm. All other reachable normal forms must agree modulo B. -/
structure ReductionReply (R : Root sig) (input value : Term sig) : Prop where
  normalForm : NormalForm R input value
  unique : ∀ other, NormalForm R input other → EquivB other value
```

**Variants.** A family is complete (`CompleteVariants`, in [`Spec/Variants.lean`](lean/TamarinAlgebra/Spec/Variants.lean)) when every normal instance of the query, with its normal forms, is covered by a member through one normal substitution. From [`Spec/MaudeOperations.lean`](lean/TamarinAlgebra/Spec/MaudeOperations.lean):

```lean
/-- The algebraic family required of plain get variants on an explicitly
coherent presentation, together with Tamarin's
freshness and substitution-only decoding obligations for each returned row. -/
structure VariantReply (R : Root sig) (q : List (Term sig)) (avoid : List Variable)
    (rows : List (Variant sig)) : Prop where
  complete : CompleteVariants R q rows
  nonempty : rows ≠ []
  safe : ∀ a ∈ rows, a.Safe q avoid
  reconstructible : ∀ a ∈ rows, a.Reconstructible R q
```

## What is in the repository

| Path | Contents |
|---|---|
| [`lean/`](lean/) | The Lean package: the specification ([`lean/TamarinAlgebra/Spec/`](lean/TamarinAlgebra/Spec/)), the contract, solvers, proofs and tests. [`lean/README.md`](lean/README.md) describes the contracts and what they cover. |
| [`native/`](native/lean_unification.c) | The C bridge. It starts the Lean runtime, packs arrays of numbers into Lean objects, calls the exported Lean functions and unpacks their replies. |
| [`src/`](src/lib.rs) | The Rust crate `tamarin-algebra-sys`: the declarations of the C bridge, generated from the C file at build time. |
| [`build.rs`](build.rs) | Checks the proofs, compiles the solvers and the bridge, and links them. |

The crate exposes numbers only. The conversion between Tamarin's terms and those numbers lives in the `tamarin-term` crate of tamarin-rs.

## What is proved

The file [`lean/TamarinAlgebra/Contract.lean`](lean/TamarinAlgebra/Contract.lean) is the contract. It lists every statement that a caller may rely on, by operation, in terms of the definitions of [`lean/TamarinAlgebra/Spec/`](lean/TamarinAlgebra/Spec/), and three manifest files beside it record its exact shape. The exported functions are in two classes:

- **Contract exports** (sixteen). The prover uses their replies as answers. Every one has theorems in the contract that say what a reply means.
- **Proposer exports** (two). Their output is only a suggestion, which a contract export checks before the prover uses it. Nothing is promised about them, so their algorithms can change freely.

The C bridge, the Rust declarations and the Lean compiler and runtime are trusted, not proved. [`lean/README.md`](lean/README.md) gives the full account of what is and is not covered.

## Build

Builds currently support x86_64 GNU/Linux only. You need Rust, [elan](https://github.com/leanprover/elan), a C toolchain and GNU binutils. Lake uses the Lean toolchain pinned in `lean/lean-toolchain`.

```sh
cargo test --locked
```

`cargo build` checks every proof and runs the export audit before it links the solvers. A build whose contract exports lack their theorems, or with an export the manifest does not list, fails to link.

To run the Lean checks directly:

```sh
cd lean
lake build TamarinAlgebra.Contract TamarinAlgebra.Runtime TamarinAlgebra.Proposers
lake env lean --run Tests/ExportAudit.lean --sources . --unpinned TamarinAlgebra.Proposers
lake env leanchecker --fresh TamarinAlgebra.Contract     # kernel replay, about four minutes
```

Cargo does not run the kernel replay; CI does.

### Skipping the proofs

Set `TAMARIN_ALGEBRA_SKIP_PROOFS=1` to build only the solvers while experimenting. Cargo warns that the proofs were not checked (only when the crate is a path dependency), and the build records the fact, as described next.

### What a build records

Every build records what it checked, so a consumer can tell a verified build from any other:

| Constant of `tamarin-algebra-sys` | Cargo metadata | Meaning |
|---|---|---|
| `PROOFS_CHECKED` | `DEP_TAMARIN_ALGEBRA_PROOFS_CHECKED` | Whether the proofs and the audit ran. |
| `LEAN_SOURCE` | `DEP_TAMARIN_ALGEBRA_SOURCE` | Which source was built. |

`LEAN_SOURCE` is built from these parts:

- **`git:<commit>`** when the crate directory is the top of a Git work tree. That is the case for a Cargo Git checkout and for a patched checkout or work tree.
- **`-dirty`** is appended when a tracked file differs from that commit, or an untracked file lies where the build sees it: in the entries of `lean/` that the build links for Lake, in `native/` or in `src/`. Untracked files elsewhere are ignored, including the `.cargo-ok` that Cargo writes into every Git checkout.
- **`sha256:<hex>`** replaces both when Git data is unavailable. The digest includes every file in the linked Lake inputs (`LEAN_ENTRIES` in `build.rs`), `native/`, `src/`, `build.rs`, `Cargo.toml` and the lockfile when present. In bytewise path order, hash each crate-relative path and its contents, each prefixed by its own little-endian 64-bit byte length.
- **`+toolchain:<name>`** is appended unless the resolved Lean prefix matches the pinned installation under elan's toolchain directory. A linked toolchain is marked as an override even if its name matches.
- **`+lake:<path>`** is appended when `TAMARIN_LAKE` chose the Lake binary.

These fields describe the source and build settings. For a reproducible release, retain the source tree and record the toolchain and final binary digests separately.

tamarin-rs prints both values on the last line of `--version`. It treats anything after the commit as a source other than the pinned revision, and its backend gate refuses a build without checked proofs or from another source.

## Use from tamarin-rs

tamarin-rs pins this repository as a Cargo Git dependency. To develop the solvers against a local checkout, select it with a Cargo patch. The consumer's lockfile records the selected source, so do not commit a lockfile changed this way.

```sh
# From the tamarin-rs root, with tamarin-algebra checked out alongside it
cargo --config 'patch."https://github.com/kmilner/tamarin-algebra.git".tamarin-algebra-sys.path="../tamarin-algebra"' \
  test -p tamarin-term --test proved_only_backend
```

## Using it from Lean

[`lean/TamarinAlgebra/Api.lean`](lean/TamarinAlgebra/Api.lean) calls the same exports on terms written as Lean values instead of machine words: `unify`, `matchTerms`, `certify`, `reduce`, `variants` and `variantsCheck`. Each has a theorem in the contract that says what its answer means, with the definitions of the specification, about the denotations of its inputs and outputs (`Theory.denote`). A reply is `.answer`, `.gaveUp`, which claims nothing, or `.malformed`, the reply to an input that does not denote; `certify` replies `.accepted`, `.rejected` or `.outOfBudget` (`CertifyVerdict`).

Require the `lean/` directory of this repository from a Lake package on the same Lean toolchain (`lean/lean-toolchain`, Lean 4.36.0; on 4.37.0-rc1 the package builds and its tests pass, but for the export audit, which is defined on 4.36 only):

```toml
[[require]]
name = "tamarin-algebra"
git = "https://github.com/kmilner/tamarin-algebra.git"
rev = "main"
subDir = "lean"
```

`import TamarinAlgebra.Api` brings the operations, `import TamarinAlgebra.Contract` their theorems too. From [`lean/Tests/ApiExample.lean`](lean/Tests/ApiExample.lean), Diffie-Hellman with one user function `h`:

```lean
/-- Diffie–Hellman, with one user function `h` of arity 1: user symbol 0. -/
def dh : Api.Theory where
  signature := { dh := true, xor := false, bp := false, mset := false, nat := false, free := #[1], ac := 0 }
  rules := []

def x : Api.Term := .var 0 .msg
def y : Api.Term := .var 1 .msg
def g : Api.Term := .name 0 .pub
def h (t : Api.Term) : Api.Term := .app (.user 0) [t]
def exp (a b : Api.Term) : Api.Term := .app .exp [a, b]
def mult (a b : Api.Term) : Api.Term := .app .mult [a, b]

#guard unify dh [(h x, h (h y))] == .answer [[(⟨0, .msg⟩, h y), (⟨1, .msg⟩, y)]]
#guard matchTerms dh [(exp g x, exp g (h y))] [⟨0, .msg⟩] == .answer [[(⟨0, .msg⟩, h y), (⟨1, .msg⟩, y)]]
#guard certify dh 100 == .accepted
#guard reduce dh (exp (exp g x) y) 100 == .answer (exp g (mult x y))
#guard variants dh [exp g x] 1000 == .answer [
  ⟨[(⟨0, .msg⟩, .var (2 ^ 63) .msg)], [exp g (.var (2 ^ 63) .msg)]⟩,
  ⟨[(⟨0, .msg⟩, .app .one [])], [g]⟩]
```

The statements, from [`lean/TamarinAlgebra/Contract.lean`](lean/TamarinAlgebra/Contract.lean). Every answer of `unify` denotes a unifier, the answers form a complete set, and none moves a variable outside the equations:

```lean
theorem unify_correct {T : Theory} {eqs : List (Term × Term)} {answers : List Subst}
    (h : unify T eqs = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ CompleteSet p σs ∧
      ∀ σ ∈ σs, DomainRestricted p σ :=
```

Every answer of `matchTerms` denotes a match that binds only variables of `bindable`, and every such match agrees with one of them ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem matchTerms_correct {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable}
    {answers : List Subst} (h : matchTerms T eqs bindable = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ Matching.Complete p (· ∈ bindable) σs :=
```

A theory `certify` accepts has rules, its builtin rules and the user's, that are range restricted, terminating and confluent modulo the axioms, keep sorts and have the finite variant property ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem certify_sound {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    ∃ R, T.equations = some R ∧ ReferenceReduction.Bound R ∧ CanonicalPresentation (ruleRoot R) ∧
      FiniteVariantProperty (ruleRoot R) :=
```

A theory accepted at a budget is accepted at every larger one (`certify_mono`). `.rejected` does not depend on the budget: no budget accepts the theory, and every larger budget rejects it ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem certify_rejected {T : Theory} {budget : Nat} (h : certify T budget = .rejected) (budget' : Nat) :
    certify T budget' ≠ .accepted :=
```

`.outOfBudget` claims nothing: the work the budget gives ran out before the certifier accepted, and a larger budget may accept the theory, reject it or run out again. `certifyReport T budget` says why `certify` replies as it does, with the same verdict (`certifyReport_verdict`): `.accepted`, `.malformed` or `.tooLarge`, `.outOfBudget check rule hint` when the work counter the budget gives the row check ran out, or `.rejected check rule`, with the check that failed and the index of the user rule it failed on. On an out-of-budget report, `hint` is what the refuter of `tamarin_theory_refute`, run with the same budget, finds when it finds something: a rule whose left side has two normal forms, which shows that no budget will certify the theory. The hint is a diagnosis only and not part of the contract; the verdict stays `.outOfBudget`. Those properties are proved in [`lean/TamarinAlgebra/Api/Report.lean`](lean/TamarinAlgebra/Api/Report.lean), outside the contract; the check and the rule are advice.

On a certified theory the answer of `reduce` is the unique normal form ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem reduce_correct {T : Theory} {budget : Nat} {t : Term} {fuel : Nat} {u : Term}
    (c : certify T budget = .accepted) (h : reduce T t fuel = .answer u) :
    ∃ R t' u', T.equations = some R ∧ T.denote t = some t' ∧ T.denote u = some u' ∧
      ReductionReply (ruleRoot R) t' u' :=
```

Both `variants` and `variantsCheck` first require `certify T fuel = .accepted` on well-formed inputs. They return `.gaveUp` if certification fails or runs out of budget. Theorems `variants_certified` and `variantsCheck_certified` recover the certificate from an answer. The same fuel value sets the certification budget and the search depth independently. The low-level wire checker still requires separate evidence of canonicality for the same table.

The answer of `variants` is a complete family of variants, each with the normal forms of its instance as values ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem variants_correct {T : Theory} {budget : Nat} {ts : List Term} {fuel : Nat} {rows : List Variant}
    (c : certify T budget = .accepted) (h : variants T ts fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' :=
```

On a certified theory every term has a normal form (`CanonicalPresentation.exists_reply`). `variantsCheck T ts family fuel` checks a family given as data with the variant check of the exports and answers it with its values; unlike `variants`, it evaluates in the kernel, so a proof can compute the family outside (with the compiled `variants`), paste it and close `variantsCheck T ts family fuel = .answer rows` by `rw [← variantsCheckK_eq]` and `decide +kernel`. The kernel checks families of a few members; for the larger families of Diffie–Hellman and bilinear-pairing rules a proof uses `native_decide`, which adds an axiom ([`lean/README.md`](lean/README.md#the-typed-api), "Discharging a family"). Its answer means what that of `variants` means ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
theorem variantsCheck_correct {T : Theory} {budget : Nat} {ts : List Term} {family : List Subst} {fuel : Nat}
    {rows : List Variant} (c : certify T budget = .accepted) (h : variantsCheck T ts family fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' :=
```

`T.equations` are the builtin rules of `Theory.builtinRules`, a table of terms in a fixed variable numbering and argument order, followed by the user rules (`equations_builtinRules`). The rules marked in that table are AC extension rules, which rewriting modulo the axioms makes redundant: the stated equations, `Theory.statedRules`, have the reductions and replies of the rules (`equations_stated_canonical`). A client with its own list of rules, in its own numbering, argument order and association of AC products, checks it with `T.rulesAgree L` (each rule of `L` an instance modulo the axioms of a rule of the theory, each stated equation an instance of a rule of `L`; it evaluates under `decide +kernel` in seconds) and reads what the statements above say of its own table ([`Contract.lean`](lean/TamarinAlgebra/Contract.lean)):

```lean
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
```

A rule of `L` that is a consequence of the rules but not an instance of one is rejected, and the fuel of `reduce` stays about the rules of the theory.

A client reads the terms of `Theory.Sig T` without the layout of that signature: the lists `Theory.freeSymbols`, `Theory.cSymbols` and `Theory.acSymbols` and the names `Theory.name` say what its symbols and atoms are (`sig_symbols`, `sig_injective`, `sig_sorts`, `sig_names`), and `Theory.equalModB` decides equality modulo the axioms for denoting terms that fit the wire format in a valid signature (`equalModB_iff`). For other inputs its `false` can mean failure. Use `Theory.equalModBChecked` to distinguish `.answer false` from `.gaveUp` and `.malformed` (`equalModBChecked_correct`). [`lean/README.md`](lean/README.md#what-a-client-may-rely-on) lists what a client may rely on; the rest of `TamarinAlgebra` is implementation.

[`lean/README.md`](lean/README.md#the-typed-api) says when each operation gives up and how the audit pins the interface.

When applying a variant in a larger context, freshen its auxiliary variables against all live variables, using one renaming for the entire substitution and value tuple. The contract uses an empty avoidance list. A generated identifier starting at `2^63` may already be in use by the caller.

## Continuous integration

The `lean-spec` job of [`ci.yml`](.github/workflows/ci.yml):

- checks the sixteen contract exports against their contracts;
- requires every other export to be a listed proposer that no contract statement mentions;
- replays the whole environment in Lean's kernel;
- audits the compiled modules from outside, and runs mutation tests of that audit;
- checks that the definitions quoted in this README are the source, verbatim;
- builds and links the Cargo package;
- compares the specification's examples with Maude 3.5.1.

Only the files that state or enforce the contract have an owner; see [`.github/CODEOWNERS`](.github/CODEOWNERS). Every other file can be changed under the gate alone.

## Licence

The repository is distributed under the GNU General Public License, version 3 only (SPDX `GPL-3.0-only`). The text is in [`COPYING`](COPYING).

Part of the code is a port of [Maude](https://github.com/maude-lang/Maude), which is licensed under the GPL, version 2 or later. To give the same answers as Maude in the same order, the Lean modules under [`lean/TamarinAlgebra/Maude/`](lean/TamarinAlgebra/Maude/) reimplement the unification and variant-narrowing algorithms of Maude 3.5.1, following its C++ source. They are derived works of Maude and carry its licence. The compiled library links them with everything else, so the library as a whole is under the GPL too.

The code that is not derived from Maude was first published under the MIT licence in tamarin-rs; that notice is kept in [`LICENSE`](LICENSE). The Lean and C history from `kmilner/tamarin-rs` up to commit `774b0c3` is preserved in this repository.
