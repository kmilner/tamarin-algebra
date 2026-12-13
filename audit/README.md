# Correctness audit of tamarin-algebra

## Remediation

The findings below describe baseline `f4458fcfc8eb483ab0dbf3a7365f653e2049a4cf`. Line numbers in the original review refer to that revision. The current tests exercise the repaired behavior.

| Finding | Change | Evidence |
| --- | --- | --- |
| Rule root crosses into query | Validate both rule roots in the original user block in the specification and runtime. | `theoryPathReduce_ruleRoot` covers every out-of-bounds root and query with a quiet poll. [Theory.lean](../lean/Tests/Theory.lean) and [the bridge test](bridge.rs) check rejection. |
| Variant acceptance without canonicality | Typed `variants` and `variantsCheck` require certification at the supplied fuel. The kernel evaluator does the same. | `variants_certified` and `variantsCheck_certified` recover the exact certificate. [Checks.lean](Checks.lean) tests the rejected fork in both orders and a certified control. |
| Concurrent cancellation | C reads the byte atomically. Rust documents the atomic writer and lifetime contract. | [Rust tests](../src/lib.rs) cover synchronized thread start, cancellation, poll budgets and reuse. The timing of a poll relative to a store remains nondeterministic. |
| Variant depth | `Decision.accepts` applies at every sufficient representable depth with unlimited work. | [The wire proof](../lean/TamarinAlgebra/Wire/VariantDecisionWire.lean) rules out exhaustion and rejection of a closed family directly. |
| Unifier overflow | Require a strict excess and an out-of-range witness. The implementation proves refusal exactly when packing its chosen family fails. | `theoryUnify_variable_self` pins success on decoded reflexive variable queries. [Capacity tests](../lean/Tests/TotalUnifyPacket.lean) exercise the last identifier and exact capacity. |
| Naming, sorting and equality | `UnifierNames.Correct` includes per-member injective renaming. `Theory.equalModBChecked` distinguishes failure from unequal terms. | `equalModBChecked_correct` covers both Boolean results. The older Boolean operation keeps its existing failure convention. |
| Native replies and provenance | Empty separators copy successfully. Status shapes and export inventory are documented. Distribution hashes cover implementation inputs, and the toolchain check compares resolved paths. | [Provenance tests](provenance.rs) vary source files and same-named toolchain directories. The build metadata cannot attest to binary contents. |

**Caller obligations.** The raw wire variant operations remain conditional. Retain the certificate for the same table or establish canonicality independently. Allocate distinct identifiers for different matching permissions and rename auxiliary variables against the live context. Only the external adapter can enforce those session-wide conditions. This checkout does not include that adapter or the live GitHub settings.

The updated [export manifest](../lean/ExportManifest.txt) adds five theorems and retains every previous statement. The [specification manifest](../lean/SpecManifest.txt) records the reviewed definition changes. The two frozen Maude references and C signatures are unchanged.

### Verification after remediation

- Lean 4.36.0 built the contract, runtime, proposer proofs and API report. Both fresh kernel replays passed. The standalone export audit accepted 423 modules, 26,969 declarations, 114 contract statements and 631 specification constants.
- All 59 pre-existing Lean regression commands, the new audit checks, 12 compiled variant cases, 13 README excerpts and the repository's Maude 3.5.1 examples passed. The mutation suite passed with the compiled standalone auditor described below. All 55 implementation mutations failed their expected proof obligations.
- The Rust tests, standalone provenance test and native bridge checks passed. The bridge test passed in 50 additional processes. The native existence decisions agreed with both independent bag arithmetic and Maude for 940 matching and 940 unification cases.
- In an isolated Lean 4.37.0-rc1 build, the contract, runtime, API report, kernel evaluation checks and API examples passed. The pinned export audit targets 4.36.0 only.

## Original audit of f4458fc

## Plan and scope

1. Establish the baseline from the tracked revision, toolchain, CI workflow, manifests and generated interface. Separate claims about decoding, mathematical correctness, completion, exact answers and the consumer.
2. Review in parallel. One reviewer traced sorts, substitution, unification and matching. A second traced builtin rules, rewriting, certification and variants. A third compared Lean exports with C and Rust. The lead reviewed the proof gate, build and tests and checked the reported issues against the sources.
3. For each operation, work from a caller's intended observation back to the theorem's hypotheses and definitions. Look for vacuous implications, shared definitions on both sides of a check, omitted freshness or representability premises, and statuses that a client could misinterpret. Compare with the independent Maude examples.
4. Rebuild, replay and run the pinned checks. Reproduce priority findings through small examples with controls. Distinguish observed results from what a different implementation satisfying the same contract could do. Give a repair and a check for each priority issue.

The repository implements the algebra service used in proof search. It does not contain the external Tamarin term encoder, session policy or proof search. This is a focused review of definitions and trust boundaries plus mechanical verification across the imported code. We reviewed selected portions of the 106,032 Lean lines by hand. No external consumer, live branch rules, full protocol corpus, other toolchain or resource ceiling was assessed.

## Priority findings

### 1. High for unchecked packets — a rule can acquire its right side from the query

**Reproduced in Lean and through the compiled Rust bridge.** In [Spec/Wire/Theory.lean](../lean/TamarinAlgebra/Spec/Wire/Theory.lean#L211) rule roots index the table's own nodes. Use three free constants A, B, C with IDs 16, 17, 18. The table has only row 0 containing A. Rule roots [0,1] therefore have no right-hand side. Ask for the second query row, always A, with fuel 8 and no interruption.

| Query rows | Path reduction | Session reduction |
| --- | --- | --- |
| B, A | success, B | malformed |
| C, A | success, C | malformed |

With a valid two-row table encoding A → B, both path calls return B. The malformed case changes the rule by changing an otherwise unused query row. No wrong answer on a valid table follows from this example.

[place and Table.packet](../lean/TamarinAlgebra/Spec/Wire/Theory.lean#L223) map a missing root to the end of the table. [Table.pathInput](../lean/TamarinAlgebra/Spec/Wire/Theory.lean#L263) and [theoryPathReduce](../lean/TamarinAlgebra/Runtime.lean#L242) append the query **before** [TableWire.input](../lean/TamarinAlgebra/Spec/Wire/Packets.lean#L68) resolves the rules. The end index now names the first appended row. [Contract.lean lines 1348–1372](../lean/TamarinAlgebra/Contract.lean#L1348) use that same decoder for both success and malformed input. The proof correctly describes the unintended interpretation. [Session reduction and variant checking](../lean/TamarinAlgebra/Spec/Wire/Tables.lean#L199) resolve rules before extending the table.

**Repair.** Check both roots of every rule against the original block before concatenation in the specification and executable. Prove that successful path decoding implies successful standalone table decoding and preserves its rules under the dictionary embedding. Test missing left and right roots, empty tables and enabled builtins. Require status 0 for the two malformed examples. Review the specification manifest diff as a semantic change.

### 2. High if the caller relies on acceptance alone — variants can depend on rule order

[lean/README.md line 1148](../lean/README.md#L1148) promises unique reconstruction even without confluence. [The actual wire contract](../lean/TamarinAlgebra/Contract.lean#L1383) requires a canonical presentation or successful certification of the same table. [The typed theorem](../lean/TamarinAlgebra/Contract.lean#L1699) also requires certification. [variantsCheck](../lean/TamarinAlgebra/Api.lean#L859) does not itself demand a certificate.

**Reproduced.** For the two ground rules A → B and A → C, certification rejects. Checking the singleton family containing the empty substitution on A nevertheless returns an answer with B. Reversing the rules returns C. Both are irreducible and distinct modulo the free theory. On the same table, the wire refuter returns true and the wire variant checker returns status 1. With only A → B, certification accepts and the checker returns B. This distinguishes local success from unique reconstruction. The example does not show that the external prover uses either answer.

**Repair.** Correct the coverage table. Have the consuming session retain evidence for the exact table it uses. Where no canonicality evidence exists, treat an accepted family as conditional. A separate theorem establishing [Reconstructible](../lean/TamarinAlgebra/Spec/Variants.lean#L43) for a specific family could justify local reconstruction. It would still need a coverage argument for completeness. Test the two rule orders in the consumer.

### 3. High when cancellation is concurrent — the shared flag has no atomic read

[The C watch](../native/lean_unification.c#L88) allows another thread to set the byte during a call. Line 120 loads it through a volatile pointer. Volatile does not provide atomic synchronization. A simultaneous write can race with this load even if the writer uses an atomic store. This is a static finding. The consumer's actual writer and whether it overlaps a call are outside the checkout.

The Lean proofs model a pure function of Unit. The bridge instead tracks whether a stateful callback ever returned true, discards stopped results and returns NULL or status 4. That reasoning depends on the C and compiled callback behaving as documented. A flag set after the last poll need not be observed.

**Repair.** Specify a shared byte with compatible atomic loads and stores, storage lifetime through the call, and one owner of the other watch fields. For a flag carrying no other data, a relaxed atomic load and matching atomic store suffice. Review the Rust writer with the bridge. Add a concurrent integration test with a synchronized start and retain the deterministic budget test. A pre-set flag tests the disposal path only.

### 4. Medium — the variant check's eventual acceptance field is vacuous

[Decision.accepts](../lean/TamarinAlgebra/Spec/Wire/VariantDecision.lean#L29) permits a natural number threshold followed by a universal quantifier over 64-bit fuel. Pick 2^64. No fuel meets the antecedent. The original probe proved the same formula for an arbitrary postcondition. The regression now uses the supplied sufficient fuel directly. This particular field cannot exclude perpetual exhaustion.

Other fields still constrain replies. [variantDemand_bounded](../lean/TamarinAlgebra/Contract.lean#L591) proves a finite mathematical depth, and [theoryVariantCheck_complete](../lean/TamarinAlgebra/Contract.lean#L1432) proves completion at a supplied sufficient depth and work allowance. Representability matters. With f(x) → x, start with f(a) and repeatedly pair the previous term with itself using a free binary symbol. After 64 levels a shared graph represents a tree with 2^64 independent redexes. [Within](../lean/TamarinAlgebra/Spec/Rewriting.lean#L297) requires strictly more steps of fuel than the path length. This is a mathematical illustration, not a runtime experiment.

**Repair.** State eventual completion over natural fuel for a mathematical checker. For the wire checker require representable demand explicitly and return a representable threshold under that premise, or rely directly on the conditional completion theorem.

### 5. Medium — unifier overflow permits more refusals than the implementation needs

[theoryUnify_correct](../lean/TamarinAlgebra/Contract.lean#L758) allows status 0 on a decoded query if some member of an existentially chosen complete family [overflows](../lean/TamarinAlgebra/Spec/Wire/Packets.lean#L57). For x = x with identifier 2^64 − 1, the fresh bound is 2^64. The empty list witnessed the former non-strict count comparison even for identity. The regression theorem now excludes identity as a witness. The current solver successfully returns identity.

[Dense.count](../lean/TamarinAlgebra/Unify/Answers/UnifierDensity.lean#L199) proves a strict inequality. [The implementation proof](../lean/TamarinAlgebra/Unify/Total/TotalUnifyDecline.lean#L25) fixes the computed family, derives an actual out-of-range identifier, then weakens the result. Complete families can also include redundant solutions, so a witness for some family does not establish that declining was necessary. The separate unsatisfiability guarantee remains meaningful. The [existence export](../lean/TamarinAlgebra/Contract.lean#L832) also gives a definite decision on a decoded query with a quiet poll, without packing a family.

**Repair.** Preserve the strict inequality and tie the refusal to a packing failure for the selected answers, or specify classes that must succeed independently of the implementation. Keep the maximum-ID identity case and a case using exactly the remaining capacity.

## Other contract and integration findings

| Area | Evidence and practical consequence | Recommended check |
| --- | --- | --- |
| Naming | [The prose](../lean/TamarinAlgebra/Contract.lean#L635) says each member is injectively renamed. The [public predicate](../lean/TamarinAlgebra/Spec/Wire/UnifierNames.lean#L309) includes [OutputRefinement](../lean/TamarinAlgebra/Spec/Unification.lean#L154), which preserves the union of instances, plus domain and freshness obligations. Set correspondence alone does not establish a pairing of members. | If clients depend on row correspondence, expose a per-member relation in the contract. Otherwise describe the semantic guarantee. No wrong renaming was observed. |
| Equality and sorts | [equalModB](../lean/TamarinAlgebra/Api.lean#L930) returns false even on the same variable with ID 2^64. [The theorem](../lean/TamarinAlgebra/Contract.lean#L1853) includes validity and encodability. [Api.lean line 550](../lean/TamarinAlgebra/Api.lean#L550) also overstates what a Msg variable may bind. Node and terms lacking a suitable sort are excluded. | Qualify [the summary](../README.md#L268). Check denotation and size before inferring disequality. Keep the Node and oversized-variable regressions. |
| Identifier scope | [Wire matching](../lean/TamarinAlgebra/Spec/Wire/Matching.lean#L18) authorizes numeric IDs. [The typed API](../lean/TamarinAlgebra/Api.lean#L502) declines conflicting permissions for variables of different sorts sharing an ID. [Variant.Safe](../lean/TamarinAlgebra/Spec/Variants.lean#L67) is instantiated with an empty avoidance list in the [typed contract](../lean/TamarinAlgebra/Contract.lean#L1679). | Encode distinct permissions with distinct IDs. Freshen auxiliary variables consistently across each substitution and value tuple relative to every live caller variable. Check the adapter with an existing variable numbered 2^63. |
| Row and status handling | [The C reader](../native/lean_unification.c#L50) returns 255 on a legal empty separator. [The size function](../native/lean_unification.c#L496) distinguishes it from a missing row. C comments at lines 241–243 omit status 0 on overflow and line 478 describes a one-word refusal where [the Maude variants reply](../lean/TamarinAlgebra/Contract.lean#L1491) carries a reason word. | Document zero-length handling and status shapes in the generated interface. Test empty conjunction versus no solution, malformed packet, refusal, stopped call and reason words through Rust. |
| Provenance | [build.rs](../build.rs#L386) reports Git state or hashes five files outside a Git checkout. [Toolchain comparison](../build.rs#L477) uses the final directory name. The fallback digest omits most implementation files, including C. | Treat these as build metadata. For reproducible release identity retain the source tree, toolchain identity and final artifact digest. Check the proof flag separately. |
| Review policy | [CODEOWNERS comments](../.github/CODEOWNERS#L8) describe 14 contract exports and older variant proposers. The [manifest](../lean/ExportManifest.txt#L105) identifies the two proposers as `apply_names` and `propose_unifier_names`. The C preamble also has an old count. | Generate the inventory from the manifest. Review actual branch settings separately. A checked-in ruleset only describes intended settings. |

## Evidence that supports the core contract

- **Algebra.** [Sorts and equivalence](../lean/TamarinAlgebra/Spec/Algebra.lean#L36) separate raw term construction from sorted images. Pub, Fresh and Nat widen to Msg. C permits swapping, AC also permits reassociation, and neither introduces a unit. Equivalence has no general rewrite constructor. [Substitution](../lean/TamarinAlgebra/Spec/Substitution.lean#L24) is simultaneous, finite-support and sort-respecting. Chasing bindings recursively in a consumer would change the semantics.
- **Unification and matching.** [CompleteSet](../lean/TamarinAlgebra/Spec/Unification.lean#L56) requires a solution of every equation and one shared factorization on all observed variables, including for nonground solutions. A complete empty family proves unsatisfiability. [Matching](../lean/TamarinAlgebra/Spec/Matching.lean#L22) substitutes only the pattern, fixes every unauthorized variable, and covers by agreement on the pattern. These definitions stand independently of the search algorithm. Minimality, order and runtime do not follow.
- **Rewriting.** [StepModulo](../lean/TamarinAlgebra/Spec/Rewriting.lean#L41) requires a genuine contextual rewrite between equivalences. A normal form must be reachable, irreducible and sort-preserving. [Certification](../lean/TamarinAlgebra/Contract.lean#L1190) establishes the positive table properties. Rejection rules out later certification. Only the separate [positive refutation](../lean/TamarinAlgebra/Contract.lean#L1264) establishes noncanonicality. The typed and wire builtin lists agree on the DH, XOR and pairing rules. [Rule transport](../lean/TamarinAlgebra/Contract.lean#L1727) covers the stated rules and a client's list satisfying the agreement test.
- **Variants.** [Coverage](../lean/TamarinAlgebra/Spec/Variants.lean#L51) uses the same normalized substitution for all input images and output components. It compares instantiated values modulo B without another reduction. This prevents independently plausible components from passing as a correlated tuple. The finite variant property concerns existence of a finite family. It provides no general time or memory bound.
- **Verification boundary.** [The standalone audit](../lean/Tests/ExportAudit.lean#L734) inspects compiled modules, restricts axioms to propositional extensionality, quotient soundness and classical choice, checks executable replacements, and compares the three manifests. Export bodies can change subject to the pinned theorems. Only Maude unification and Maude variants have whole-reply equality to frozen Lean references. This establishes stability against those references. Exact agreement with a particular Maude installation remains an empirical question.
- **Native build.** [Cargo](../build.rs#L605) normally elaborates the contract and runs the standalone audit before linking. The proof skip option changes that, and fresh kernel replay is separate. C prototypes are checked against generated declarations and Rust types are derived from C. These checks do not prove same-typed argument order, decoding by the consumer, lifetimes, or thread behavior. The proposer outputs require their intended checking or test-only use. Client-side `native_decide` also has a different trust basis from kernel evaluation.

## Baseline verification results

| Check | Result |
| --- | --- |
| Fresh build of Contract, Runtime, Proposers and Api.Report | Passed, 850 Lake jobs. The root audit checked 26,916 declarations. |
| Fresh kernel replay | Both Contract and Api.Report returned exit code 0. |
| Standalone export audit including Proposers | Passed across 423 modules and 26,941 declarations. It checked 16 contract exports, 2 proposers, 109 distinct contract statements, 625 specification constants, 2 behaviour statements and 1,436 reference constants. |
| Mutation suite | Passed with the standalone audit compiled from the same Lean source. All 55 implementation mutations broke their expected obligations. The independent audit also caught the test import that replaced the in-module audit. |
| Pinned CI Lean regressions | All 59 individual invocations passed. The compiled executable also passed 12 rule-shaped variant cases. |
| Documentation and Maude | All 13 quoted excerpts matched. The repository's Maude 3.5.1 examples passed. |
| Cargo and C | Both Rust tests passed with proofs enabled. The C bridge passed a strict syntax check. The manifest, C declarations and Lean export names agreed on all 18 symbols. |
| New Lean checks | Passed. A kernel decision confirms that the malformed standalone table passes path decoding and fails session decoding. The file also contains the two proofs about thresholds and the typed examples above. |
| New native checks | Passed on the recorded revision. Reproduced finding 1, checked all 32 builtin flag combinations and an unknown bit, refuted the nonconfluent fork, read a zero-length separator, exhausted a poll budget, reused the watch, and observed pre-set cancellation for both row and scalar results. No concurrent writes were attempted. |
| Additional differential cases | The compiled bridge, bag arithmetic and Maude agreed on all 940 matching and 940 unification decisions. Each set had 259 positive and 681 negative results. |

## Reproduction

Run from the repository root on the pinned toolchain with Maude 3.5.1 on PATH. The regression checks now expect the repaired behavior. The Rust probe expects a build with proofs enabled.

```sh
cd lean
lake build TamarinAlgebra.Contract TamarinAlgebra.Runtime TamarinAlgebra.Proposers TamarinAlgebra.Api.Report
lake env leanchecker --fresh TamarinAlgebra.Contract
lake env leanchecker --fresh TamarinAlgebra.Api.Report
lake env lean --run Tests/ExportAudit.lean --sources . --unpinned TamarinAlgebra.Proposers
lake env lean ../audit/Checks.lean
lake exe api-rule-variants
python3 Tests/check_readme_spec.py
python3 Tests/check_audit.py
cd ..
python3 lean/Tests/check_maude_operations.py "$(command -v maude)"
cargo test --locked
cargo build --locked
rustc --edition 2024 --test audit/provenance.rs -o target/provenance-test
target/provenance-test
rustc --edition 2024 audit/bridge.rs --extern tamarin_algebra_sys=target/debug/libtamarin_algebra_sys.rlib -o target/audit-bridge
python3 audit/compare.py target/audit-bridge
```

The completed mutation run used a native build of `Tests/ExportAudit.lean` for speed. From `lean/`, the commands were `lake env lean -c ../target/audit-native.c Tests/ExportAudit.lean` and `lake env leanc -O2 -o ../target/audit-native ../target/audit-native.c`. In memory, only the standalone invocation in `check_audit.py` changed from `lake env lean --run Tests/ExportAudit.lean` to `lake env ../target/audit-native`. The inputs and assertions were unchanged. Both versions passed the baseline with identical counts. The redundant baseline interpreted mutation run lost its build artifacts when the remediation rebuild began. The compiled mutation run is the basis for the result reported here.

The individual Lean regression commands are listed in the [lean-spec job](../.github/workflows/ci.yml#L43). The compiled variant executable compares counts with stored expectations and checks each family. The repository's Maude script checks selected observations against an actual Maude process. Neither alone compares all native outputs with Maude.

[bridge.rs](bridge.rs) also enumerates 940 equations over one user AC operator. The left side has 0–3 copies each of X and Y and 0–2 copies of A. The ground right side has 1–5 total copies of A and B. Empty sides are excluded. An independent finite oracle tries every nonempty subbag for each variable. This is exhaustive for the chosen equations because no unit, cancellation or additional symbols can remove an extra factor. [compare.py](compare.py) asks Maude about the same equations. The experiment covers existence only. It does not establish general mixed-symbol completeness, row order or minimality.
