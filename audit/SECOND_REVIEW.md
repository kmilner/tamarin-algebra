# Second correctness review, 13 December 2026

## Follow-up changes

The review below records the **pre-fix** behavior of the consumer at `2a9a5680`. The local `tamarin-rs-cert` fixes now apply the following rules.

- Every Lean-enabled protocol session checks the presentation before returning a handle. A positive refutation is an error for all three backends. When certification is inconclusive the loader reports the assumption even under `--quiet`. Its `--quit-on-warning` mode refuses such a load. A Maude-only build has no Lean checker.
- Permutation pruning checks the full domain under the proposed exchange, validates a bijection of message variables, and replays the witness on the original terms before removing a branch. Traced and untraced calls use the same decision. Ambiguous evidence retains the branch.
- Local matching and unification check sorts recursively at the binding boundary. A variable that can still narrow in a natural sum is deferred to the residual solver during unification. The subject of a match stays rigid.

The [consumer regression](consumer.rs) now asserts the repaired outcomes. The Lean example still documents why one-way matching alone is insufficient. These edits leave the worker stack and the pinned dependency unchanged.

### Verification after the follow-up

With the repaired algebra working tree and the updated consumer, 548 active term tests passed (three pre-existing ignores). All 35 active equation-store tests passed. I separately ran the ignored permutation sample, with zero non-renaming witnesses among the 904 checked matches for each of Maude and Native. Both cross-repository regressions passed.

The protocol run passed 46 of 47 selected Lean integration tests and 30 of 31 native tests on its first pass. Both failures expected the old handling of refuted equations. The YubiKey multiset model had expected six verdicts from a refuted projection. The conflicting projection fixture had expected the later variant error. I updated those assertions and reran both successfully, including a check that no output file appears. All 78 selected protocol tests therefore passed across the runs. Before the separate pretty-printer fix below, the excluded group DH case aborted the debug worker with exit 134 and zero bytes on stdout in a direct ProvedOnly run. No stack change was made.

With the unchanged Cargo.lock pin to `f4458fc`, all 10 focused tests passed using `--offline --locked`, including both cross-repository checks and the YubiKey refusal. The Maude-only consumer passes `cargo check --no-default-features`. It cannot perform the Lean admission check.

### Group DH stack follow-up

In the debug build, the `A-GDH2.spthy` example failed after theory closure. A trace from a disposable instrumented build showed repeated calls to `above_nest` in `crates/tamarin-utils/src/pretty_hpj.rs`. After replacing this recursion with an explicit stack, a second trace showed recursive destruction of the retained layout through `Doc` and `LazyRight`. The renderer now consumes the chosen layout while emitting it. Unused alternatives stay lazy. No instrumentation or worker stack adjustment is part of the fix.

All 88 utility tests and two documentation tests passed, including new regressions for 100,000 text runs and lazy line breaking. Four consumer integration checks passed, including the original group DH comparison with Maude on the unchanged 64 MiB worker stack. Debug ProvedOnly output agreed byte-for-byte with the existing release and CI binaries after excluding the Git revision, compilation timestamp and elapsed time. The run prints the model with analysis incomplete. This verifies output generation, not a protocol proof or a general bound on stack use.

## Original decision

**Decision. Hold unconditional approval of end-to-end verdicts.** The strongest evidence concerns the repaired Lean algebra under its stated hypotheses. The two highest-priority issues concern what proof search does with those results. Neither demonstrates an erroneous Lean theorem or a wrong protocol verdict on a certified theory.

## Scope and plan

I reviewed the working tree after the [first remediation](README.md) on top of `f4458fcfc8eb483ab0dbf3a7365f653e2049a4cf`. Three parallel reviews covered the meaning of terms and substitutions, the rewrite presentation, and the wire interface and consumer. I then tested their conclusions in an isolated consumer. The priorities were the following.

1. Compare the actual equations and sorts with the caller and upstream definitions. A correct proof about different equations would give little assurance.
2. Check which Lean conclusions require hypotheses, and trace those hypotheses all the way to verdicts.
3. Check whether downstream transformations preserve solution coverage, including when the caller gets a different valid answer from the algebra.
4. Replay proofs and exercise the compiled path against protocol examples and an independent Maude process.

Consumer references below are relative to `tamarin-rs-cert@2a9a5680b5cd7483de0fae6d471ccf974777a561`. Its `crates/tamarin-term/Cargo.toml:32` and `Cargo.lock:1417–1419` pin the **old** algebra revision. I used a clean archive, its upstream submodule at `a75fec7ff13cbfcbb0a67813afb16707e981c06e`, and a temporary Cargo path override to this repaired checkout. No consumer checkout or dependency pin was changed. This tests a prospective integration. It does not establish what is deployed.

## 1. A refuted rewrite theory can still yield a verdict

**High priority for any workflow that treats the CLI verdict as unconditional.** For `unionUD(add(x,y)) = x` with commutative, associative `add`, one ground term reduces to either of two distinct atoms. The [refuter theorem](../lean/TamarinAlgebra/Contract.lean#L1304) makes a positive refutation decisive. Failure to certify alone would leave the question open.

[Path reduction](../lean/TamarinAlgebra/Contract.lean#L1383) can legitimately find an irreducible result here. Uniqueness does not follow. The [wire variant checker](../lean/TamarinAlgebra/Contract.lean#L1425) requires canonicality to infer complete variants. A [certificate on the same table](../lean/TamarinAlgebra/Contract.lean#L1449) supplies that premise. Rechecking a family cannot repair a false premise.

In `crates/tamarin-term/src/algebra_session.rs:2014–2031,2812–2819,2878–2893,5036–5095`, protocol sessions allow author assumptions even on `proved-only`. The code records these answers as assumed. In `crates/tamarin-server/src/theory_loader.rs:271–299`, a refutation triggers a warning that quiet mode suppresses. This is deliberate behavior tested in `crates/tamarin-prover/tests/lean_unification.rs:1214–1255`.

**Observed on the compiled CLI.** With the supplied `native_refuted_union.spthy` fixture and Maude unavailable to the process, both normal and quiet runs exited 0 and printed `Reachable (exists-trace): verified (4 steps)`. Normal stderr explicitly said convergence had been disproved. Quiet mode hid this result. Both outputs retained a generic warning that the equations are outside a sufficient syntactic class. The experiment establishes what is reported, without establishing that this specific reachability verdict is false.

**Acceptance criterion.** Refutation must preclude definitive verdicts even in quiet mode. Handle unknown convergence separately. Require same-table evidence in strict runs, or expose any remaining assumptions in the machine-readable result. Review author-supplied variants and precomputed rules independently of the algebra build flag.

## 2. Permutation pruning needs a stronger invariant

**High impact if reached.** [CompleteSet](../lean/TamarinAlgebra/Spec/Unification.lean#L8) allows redundant solutions. For multiset union without a unit, consider `x + y = z + a`. Write solutions in order `(x,y,z)`. A complete family contains `(t,a,t)`, its swap, `(u,v+a,u+v)`, and its swap. Adding `(a,a,a)` preserves completeness.

The consumer can match `(t,a,t)` against `(a,a,a)` with `t ↦ a`. That is an instantiation. It cannot be inverted as a variable renaming. If the general arm and its swap are dropped, there is no remaining solution for `z = c` with a distinct atom `c`. A split arm requires at least two atoms in `z`.

The [executable Lean example](Coverage.lean) checks both complete families, the two directions of matching, and rejection after dropping the general arms, even retaining both split orientations. The current generator produced four arms. The redundant fifth arm was added deliberately to test the contract.

See `crates/tamarin-theory/src/tools/equation_store.rs:304–385,1579–1584,1836–1848` and the AC constructor call in `crates/tamarin-theory/src/constraint/solver/reduction.rs:1944–1955`. The filter compares both earlier and later arms and accepts one-way matching as renaming.

**Acceptance criterion.** Require equal domains and a bijective, sort-preserving variable renaming after the permitted swap, or prove that each dropped arm is covered by surviving arms. Keep ambiguous cases. Test the redundant family and permutations of it. A guarantee about one generator's present output would need to survive every transformation before pruning.

**Observed in the consumer.** The [diagnostic](consumer.rs) uses the public ProvedOnly session and actual equation store. On the generated family the filter retained a general and a split representative. With the fifth arm it retained the ground and a split representative. This reproduces coverage loss with a contract-valid input. I did not observe the ordinary prover generate that input.

As a control I extended the consumer's exploratory sample (`equation_store_tests.rs:1389–1492`) to include ProvedOnly. Each of ProvedOnly, Native and Maude produced 120 disjunctions on unions of two to four atoms, with 1,195 drops and 904 classified as matches up to renaming. The sample found zero non-variable or non-injective witnesses. This is a bounded check of the witnesses, not a coverage theorem.

## 3. Native and ProvedOnly disagree on a kind-level input

**Lower priority.** In a pairing session, `x:Msg = pair(i:Node,a:Pub)` has an arity-correct right side whose first argument cannot inhabit the required message sort. The [sort rules](../lean/TamarinAlgebra/Spec/Algebra.lean#L108) exclude it as a message image. The [session diagnostic](consumer.rs) returned one answer under Native and none under ProvedOnly. The free unifier checks the outer sort in `crates/tamarin-term/src/unification.rs:223–238,261–273` and `lterm.rs:315–324`. Require recursive sort checks before this shortcut or route these inputs through Lean. I found no evidence that well-sorted protocols expose this discrepancy.

## What checked out

- The comparison of [built-in Lean equations](../lean/TamarinAlgebra/Spec/Wire/Theory.lean#L149) with `crates/tamarin-term/src/builtin.rs:245–295` matched all 19 rule trees including orientation and variable IDs. The upstream `lib/term/src/Term/Builtin/Rules.hs:44–97` gives the same 13 DH, three bilinear, and three XOR rules. Commutativity covers either pairing argument. Multiset union has no unit here. The adapter adds other rules separately. This comparison does not certify arbitrary user rules.
- The adapter's declaration IDs, C versus AC classification, arities, bilinear activation of DH, ordinary variable identities, fresh names and matching scopes aligned with the reviewed definitions. The typed Lean API also admits natural-number literals when natural-number operators are disabled. The consumer excludes those literals.
- In `crates/tamarin-term/src/lean_unification/whole/`, certified reduction uses the original packet, variant reading checks the query domain, and the unifier reader handles empty separators. This is source review of the mapping. The kernel does not verify the Rust or C representation.
- The [backend table](../lean/README.md#L104) calls Maude the universal default. For this consumer `crates/tamarin-term/src/algebra_backend.rs:32–93` selects Native with the default feature and allows Rust to answer some requests directly. Specify the backend explicitly and record the binary version. The build checks in `scripts/backend_gate.py:559–590` are separate from verification of the active equations.

## Reproduction

Run these commands from this repository for the Lean checks.

```sh
cd lean
lake env lean ../audit/Checks.lean
lake env lean ../audit/Coverage.lean
lake env leanchecker --fresh TamarinAlgebra.Contract
lake env leanchecker --fresh TamarinAlgebra.Api.Report
lake env lean --run Tests/ExportAudit.lean --sources .
```

In a disposable copy of the stated consumer and submodule, point Cargo at this working tree using the following `patch.toml`, substituting its absolute directory.

```toml
[patch."https://github.com/kmilner/tamarin-algebra.git"]
tamarin-algebra-sys = { path = "/absolute/path/to/tamarin-algebra" }
```

Copy [consumer.rs](consumer.rs) to `crates/tamarin-prover/tests/assurance.rs` in the disposable copy. Its updated assertions should fail on the original consumer and pass with the fixes. With the dependencies cached and Maude available on PATH, run the following.

```sh
export MAUDE_PATH="$(command -v maude)"
cargo --offline --config patch.toml test -p tamarin-term --features unify-fidelity-check --no-fail-fast
cargo --offline --config patch.toml test -p tamarin-prover --test lean_unification --test native_backend --features unify-fidelity-check --no-fail-fast -- --test-threads=3
cargo --offline --config patch.toml test -p tamarin-prover --test assurance --features unify-fidelity-check -- --nocapture
target/debug/tamarin-rs --with-maude=/nonexistent --algebra-backend=proved-only --processors=1 --prove crates/tamarin-prover/tests/fixtures/native_refuted_union.spthy
# Repeat with --quiet and compare the verdict and convergence diagnostics.
```

## Verification results from this review

- Both fresh kernel replays passed. The audit regressions and the new coverage example passed. The standalone compiled auditor checked 423 modules, 26,969 declarations, 114 contract statements, 631 specification constants and both frozen behavior statements. The isolated build also ran the interpreted export audit. The CLI reported proofs checked and correctly identified the unpinned working tree.
- The consumer's term suite passed 546 tests with unifier fidelity checks enabled, including the generated coverage test. Three pre-existing ignores cover timing, a long uninterrupted search and a known memory-intensive AC enumeration. I did not run those three. The two additional diagnostic tests reproduced the expected discrepancies.
- The unchanged consumer passed 31/31 native backend tests and 46/47 Lean integration tests. Cases that passed include proof comparisons with Maude, DH, bilinear pairings, XOR, multisets, cancellation, and failure propagation. Passing the refutation regression confirms the warning policy in finding 1.
- The remaining case, `received_base_towers_preserve_group_dh_rule_variants_without_maude`, aborted on the Maude reference run before comparing results. Direct runs on `experiments/A-GDH2.spthy` reproduced a Rayon worker stack overflow after theory closure with Maude, Native and ProvedOnly in the unoptimized debug build. All three exited 134. This is a failure to return output. It provides no evidence of differing solutions.
- In the disposable copy only, increasing the Rayon stack from 64 to 256 MiB in `crates/tamarin-prover/src/run.rs:1578` and rerunning the single test passed the Maude versus ProvedOnly output comparison. That isolates a resource issue for this build. The stock debug build still fails this case. No release-build conclusion follows.

## Release decision

Before relying on definitive verdicts, enforce the convergence policy at publication, establish coverage preservation for pruning, and rerun these checks on the exact pinned release artifact. Keep any incomplete search distinct from a negative answer. The kernel checks the Lean declarations. It does not establish the correctness of compilation, the native bridge, the consumer's encoding and proof search, or the correspondence of a supplied protocol model with the intended system.
