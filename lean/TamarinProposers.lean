import Tamarin
import Tamarin.Theory.ReductionSignatureExtension
import Tamarin.Wire.CheckedReductionPacket
import Tamarin.Wire.Fixtures.DHConstructorWireData
import Tamarin.Wire.Fixtures.DHWireData
import Tamarin.Rewrite.Tables.TablePresentation
import Tamarin.Wire.CertifiedReductionWire
import Tamarin.Wire.VariantCheckWire
import Tamarin.Wire.SessionTableWire
import Tamarin.Wire.VariantDecisionWire
import Tamarin.Wire.TotalUnifyPacket
import Tamarin.Wire.TotalMatchPacket
import Tamarin.Theory.SignatureExtension
import Tamarin.Theory.MatchingSignatureExtension
import Tamarin.Variants.UnavailableSort
import Tamarin.Variants.VariantSortRestriction

/-!
# Theorems that are not part of the contract

Nothing in this module is promised to a caller. It is not the proof root, the
export audit does not pin its statements, and it has no owner: a theorem here
can be restated, weakened or deleted under the gate alone.

Two kinds of theorem live here. (The theorems about the proposer exports of
the specialised variant solvers, once contract statements, were removed with
those exports.)

* Coverage statements that are stated relative to a reference procedure (a
  classifier, a bounded search, a retry schedule): when a search must
  succeed, which tables a generator must accept. The contract keeps what a reply of a contract export
  means and does not limit declining through such a procedure, because that
  pinned the procedure itself.
* Library facts that mention no export (reference procedures, encodings,
  narrowing lemmas). They were pinned in the proof root without stating
  anything about exported code.

CI builds this module, so a change that breaks one of these proofs is seen.
Repairing or deleting the theorem needs no owner review.
-/


namespace Tamarin

/-- Unification modulo free, commutative and associative-commutative symbols
is finitary: every simultaneous problem, including kind-level inputs and
caller-reserved names, has a finite complete family that leaves other
variables alone and avoids those names. No search is named here.
`theoryUnify_correct` in the proof root says what the export returns. -/
theorem mixedUnification_finitary {s : Signature}
    [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
    (p : Problem s) (avoid : List Variable) :
    ∃ answers, (Outcome.complete answers).CorrectIn p avoid :=
  ⟨_,MixedUnification.unify_correct rfl⟩

/-- Filtering witnesses of an unavailable sort preserves coverage on actual
module substitutions, including all the values of a packed query. -/
theorem checkedVariants_withoutNat {s : Signature} {R : Rewriting.Root s} {q rows}
    (reply : CheckedVariants.Reply R q rows) (ρ : Substitution s)
    (clean : ∀ v, Rewriting.Observed q v → UnavailableSort.marked .nat (ρ.image v) = false)
    (normal : Rewriting.Normalized R ρ) (values : List (Term s))
    (forms : Rewriting.Aligned (fun t u => Rewriting.NormalForm R (ρ.apply t) u) q values) :
    ∃ a ∈ rows.filter (VariantSortRestriction.allowed q), a.Covers R q ρ values :=
  VariantSortRestriction.complete_on_module reply.toVariantReply ρ clean normal values forms

/-- The active-table reference supplies all four operations. Its hypotheses
are properties of the presentation emitted by the caller. -/
def referenceActiveTable {s : Signature}
    [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
    (rules : List (Equation s)) (bound : ReferenceReduction.Bound rules)
    (canonical : MaudeOperations.CanonicalPresentation (Rewriting.ruleRoot rules))
    (finite : MaudeOperations.FiniteVariantProperty (Rewriting.ruleRoot rules)) :
    MaudeOperations.Reference s rules := TableNarrowing.reference bound canonical finite

/-- A bare local call may omit all unrelated input variables. Its whole
opened answer must avoid those keys before the caller adds their identities. -/
theorem variantJoinLeaf_complete : Rewriting.VariantJoin.LeafSemantic :=
  Rewriting.VariantJoin.leafSemantic

open Rewriting Rewriting.RootNarrowing in
theorem rootNarrowing_csu {s : Signature} {R : Root s} (p : Schema R) (q : Term s)
    (apart : ∀ w, p.lhs.Occurs w → ¬q.Occurs w) {rows} (csu : CompleteSet (p.problem q) rows)
    (ρ : Substitution s) (u : Term s) :
    (∀ μ ∈ rows, StepModulo R (μ.apply q) (μ.apply p.rhs)) ∧
    ((∃ τ : Substitution s, EquivB (ρ.apply q) (τ.apply p.lhs) ∧ EquivB u (τ.apply p.rhs)) ↔
      ∃ μ ∈ rows, Fits q ρ u μ (μ.apply p.rhs)) :=
  ⟨fun _ mem => p.replay q csu mem,p.lift_iff q apart csu ρ u⟩

open Rewriting Rewriting.RootNarrowing in
theorem acNarrowingCoversSubbag {s : Signature} [DecidableEq s.ACSym] {R : Root s} (p : Schema R)
    (q : Term s) (f : s.ACSym) (z : Variable) (sort : z.sort = s.acSort f) (fresh : ¬p.lhs.Occurs z)
    (apart : ∀ v, (p.extend f z).lhs.Occurs v → ¬q.Occurs v) {bare extended}
    (bc : CompleteSet (p.problem q) bare) (ec : CompleteSet ((p.extend f z).problem q) extended)
    (ρ τ : Substitution s) (typed : HasSort (ρ.apply q) (s.acSort f))
    (hit : DHProduct.Subbag f (τ.apply p.lhs) (ρ.apply q)) :
    ∃ u, StepModulo R (ρ.apply q) u ∧
      ((EquivB (ρ.apply q) (τ.apply p.lhs) ∧ EquivB u (τ.apply p.rhs) ∧
        ∃ μ ∈ bare, Fits q ρ u μ (μ.apply p.rhs)) ∨
       ∃ rest, EquivB (ρ.apply q) (.ac f (τ.apply p.lhs) rest) ∧ EquivB u (.ac f (τ.apply p.rhs) rest) ∧
         ∃ μ ∈ extended, Fits q ρ u μ (μ.apply (p.extend f z).rhs)) :=
  p.subbag_lift q f z sort fresh apart bc ec ρ τ typed hit

open Rewriting Rewriting.RootNarrowing in
theorem narrowingFrontier_complete {s : Signature} (rules : List (Equation s)) (t : Term s)
    (states kept : List (VariantJoin.Row s (VariantJoin.LocalKey t) Unit)) (answers : List (Variant s))
    (vars : Normalized (ruleRoot rules) Substitution.identity)
    (certificate : Certificate rules t states kept answers) : CompleteVariants (ruleRoot rules) [t] answers :=
  certificate.complete vars

open Rewriting Rewriting.ConstructorVariants in
theorem acPairUnifierExclusion_stable {s : Signature} (rules : List (Equation s))
    (apps : ∀ r ∈ rules, Application r.lhs) (f : s.ACSym) (a b : Term s)
    (ha : AtomicACPair.Atomic f a) (hb : AtomicACPair.Atomic f b)
    (na : StableVariants.Stable (ruleRoot rules) a) (nb : StableVariants.Stable (ruleRoot rules) b)
    (closed : ∀ r ∈ rules, head r.lhs = .ac f →
      2 < (Cancellation.flatten f r.lhs).length ∨ ACUnifierExclusion.Refuted (.ac f a b) r.lhs) :
    StableVariants.Stable (ruleRoot rules) (.ac f a b) :=
  ACUnifierExclusion.pairStable rules apps f a b ha hb na nb closed

open Rewriting Rewriting.ConstructorVariants Rewriting.ACUnifierExclusion Cancellation in
theorem acPairUnifierExclusion_normal {s : Signature} (rules : List (Equation s))
    (apps : ∀ r ∈ rules, Application r.lhs) (f : s.ACSym) (a b : Term s)
    (ha : flatten f a = [classOf a]) (hb : flatten f b = [classOf b])
    (na : Normal (ruleRoot rules) a) (nb : Normal (ruleRoot rules) b)
    (bucket : ∀ r ∈ rules, head r.lhs = .ac f →
      2 < (flatten f r.lhs).length ∨ Refuted (.ac f a b) r.lhs) :
    Normal (ruleRoot rules) (.ac f a b) := by
  simpa only [Substitution.apply_identity] using pairAt rules apps f a b Substitution.identity
    (by simpa using ha) (by simpa using hb) (by simpa using na) (by simpa using nb) bucket

/-- The caller can allocate finite branch-local slot names. This obligation
applies to decoded witness-bearing packets independently of the allocator. -/
theorem callerAllocated_complete {sig : Signature} {ι : Type} (r : Request sig) (arms : List ι)
    (raw out : ι → Substitution sig)
    (assign : (i : ι) → CallerFreshening.Allocation (CallerFreshening.sources r.problem (raw i)))
    (rep : ∀ i ∈ arms, CallerFreshening.RepresentsMod r.problem (raw i) (out i) (assign i))
    (fresh : ∀ i ∈ arms, CallerFreshening.Avoids r (raw i) (assign i))
    (complete : CompleteSet r.problem (arms.map raw)) :
    (Outcome.complete (arms.map out)).CorrectIn r.problem r.avoid :=
  (CallerFreshening.refinement_mod r arms raw out assign rep fresh).preserves_correct complete

/-- Optimizing the matrix kernel must preserve its interpretation on compound operands. -/
theorem exportedOperandLifting_correct : OperandAbstraction.PacketLifting Homogeneous.solve :=
  OperandAbstraction.packet_complete Homogeneous.solve_correct

theorem exportedNestedACLifting_correct : OperandAbstraction.NestedLifting Homogeneous.solve :=
  OperandAbstraction.nested_lifting Homogeneous.solve_correct

/-- Dropping a flat projected answer with the same incidence key as a
retained answer preserves instantiation on all original input variables. -/
theorem flatAnswerKeys_cover {sig : Signature} {inputs : List Variable} {σ τ : Substitution sig}
    (p : Problem sig) (domain : ∀ v, p.Occurs v → v ∈ inputs)
    (a : FlatAnswerIncidence.View inputs σ) (b : FlatAnswerIncidence.View inputs τ)
    (key : FlatAnswerIncidence.SameKey a b) :
    Substitution.InstanceOn p.Occurs σ τ ∧ Substitution.InstanceOn p.Occurs τ σ :=
  FlatAnswerIncidence.covers p domain a b key

open Rewriting in
theorem binaryACParityClassification {sig : Signature} (T : BinaryXor.Table sig) {a b out : Term sig}
    (ha : BinaryXor.Good T a) (hb : BinaryXor.Good T b) (nf : NormalForm T.R (.ac T.f a b) out) :
    ∃ shape, BinaryXor.Instance T a b out shape :=
  BinaryXor.classify T ha hb nf

open Rewriting Rewriting.VariantJoin in
/-- Project joined XOR rows back onto the original tuple. Shared input variables
and repeated observations use the same substitution in every position. -/
theorem joinedXorVariants_packed {sig : Signature} {A : Type} {keys : List Variable}
    (T : FreshXor.Table sig) (op : A → Term sig) (admit : ∀ a, FreshXor.Observation T.f (op a))
    (rows : List (Row sig (Key keys) A)) (exactRows : Exact T.R Subtype.val op rows)
    (typed : ∀ r ∈ rows, r.Sorted) (normal : ∀ r ∈ rows, r.IsNormal T.R)
    (slots : List (Sum A (Term sig))) (used : ∀ a, .inl a ∈ slots)
    (scope : ∀ v, Observed (slots.map (packedInput op)) v → v ∈ keys)
    (n : Term sig → Term sig) (stable : ∀ t, .inr t ∈ slots → StableVariants.Representative T.R t (n t)) :
    CompleteVariants T.R (slots.map (packedInput op)) (packRows rows typed slots n) ∧
      ∀ answer ∈ packRows rows typed slots n, answer.Reconstructible T.R (slots.map (packedInput op)) :=
  exactRows.packedRepresentatives (ConstructorVariants.constructor_normal T.rules T.apps).1
    typed normal slots used scope n stable fun ρ hn a _ _ => (admit a).unique ρ hn

open Rewriting Rewriting.VariantJoin in
/-- Packed flat XOR operations may have any arity ≥ 2, repeat variables across
operations and share stable observers. Pruning can discard an intermediate
row only when a more general row covers its inputs and every output. -/
theorem joinedFlatXorVariants_packed {sig : Signature} {A : Type} {keys : List Variable}
    (T : FreshXor.Flat.Table sig) (op : A → Term sig) (admit : ∀ a, FreshXor.Flat.Observation T (op a))
    (rows kept : List (Row sig (Key keys) A)) (exactRows : Exact T.R Subtype.val op rows)
    (subset : ∀ r ∈ kept, r ∈ rows) (measure : Row sig (Key keys) A → Nat)
    (removed : ∀ r ∈ rows, r ∉ kept → ∃ p ∈ rows, measure p < measure r ∧ p.Subsumes r)
    (typed : ∀ r ∈ kept, r.Sorted) (normal : ∀ r ∈ kept, r.IsNormal T.R)
    (slots : List (Sum A (Term sig))) (used : ∀ a, .inl a ∈ slots)
    (scope : ∀ v, Observed (slots.map (packedInput op)) v → v ∈ keys)
    (n : Term sig → Term sig) (stable : ∀ t, .inr t ∈ slots → StableVariants.Representative T.R t (n t)) :
    CompleteVariants T.R (slots.map (packedInput op)) (packRows kept typed slots n) ∧
      ∀ answer ∈ packRows kept typed slots n, answer.Reconstructible T.R (slots.map (packedInput op)) := by
  have vars := (ConstructorVariants.constructor_normal T.rules T.apps).1
  exact (exactRows.prunedByRank vars subset measure removed).packedRepresentatives vars
    typed normal slots used scope n stable fun ρ hn a _ _ => (admit a).unique ρ hn

end Tamarin

namespace Tamarin.Rewriting.VariantReconstruction
variable {sig : Signature} {R : Root sig}

/-- Every substitution packet in the pairing backend uses this reference
decoder. Projection rewriting has unique normal forms modulo B on all inputs. -/
theorem pairing (q : List Pairing.PTerm) (σ : Pairing.PSubst) :
    (Pairing.referenceVariant q σ).Reconstructible Pairing.root q := by
  intro values hv
  apply Aligned.map_right hv
  intro t _ u hu
  exact Pairing.normal_unique_modulo (Pairing.rewriting_reducesModulo hu.1)
    (.rewrite (Pairing.normalize_reduces (σ.apply t))) ((Pairing.normal_iff_rewriting _).mpr hu.2.1)
    (Pairing.normalize_normal _)

end Tamarin.Rewriting.VariantReconstruction

/-- Every substitution decoded by the shared pairing contract determines all packed values modulo B. -/
theorem Tamarin.exportedPairing_reconstruction (q : List Tamarin.Pairing.PTerm) (σ : Tamarin.Pairing.PSubst) :
    (Tamarin.Pairing.referenceVariant q σ).Reconstructible Tamarin.Pairing.root q :=
  Tamarin.Rewriting.VariantReconstruction.pairing q σ

/-- Pin the reference nonground conversion to the existing output-boundary
contract. It is no ABI export and no proof of the Rust reifiers. -/
theorem Tamarin.referenceFreshening_refines {sig : Tamarin.Signature}
    (request : Tamarin.Request sig) (answers : List (Tamarin.Substitution sig)) :
    Tamarin.OutputRefinement request answers
      (answers.map (Tamarin.FreshAnswer.freshen request.problem request.avoid)) :=
  Tamarin.FreshAnswer.output_refinement request answers

/-- The reference term boundary must preserve every well-sorted input exactly,
and checked decoding must reject terms outside the declared sort. This still
requires a faithful Rust identity table and a validated memory-layout adapter. -/
theorem Tamarin.referenceTermEncoding_roundTrip {sig : Tamarin.Signature}
    (codec : Tamarin.SignatureEncoding sig) (t : Tamarin.Term sig)
    (s : Tamarin.SortId) (h : Tamarin.HasSort t s) :
    Tamarin.TermEncoding.decodeChecked codec s (Tamarin.TermEncoding.encode codec t) = some t :=
  Tamarin.TermEncoding.decodeChecked_encode codec t s h

theorem Tamarin.referenceTermDecoding_correct {sig : Tamarin.Signature}
    (codec : Tamarin.SignatureEncoding sig) (s : Tamarin.SortId)
    (raw : Tamarin.NumericTerm) (t : Tamarin.Term sig) :
    Tamarin.TermEncoding.decodeChecked codec s raw = some t ↔
      Tamarin.TermEncoding.decode codec raw = some t ∧ Tamarin.HasSort t s :=
  Tamarin.TermEncoding.decodeChecked_iff codec s raw t

theorem Tamarin.referenceACFlattening_correct {sig : Tamarin.Signature}
    [DecidableEq sig.ACSym] (f : sig.ACSym) (t : Tamarin.Term sig)
    (h : Tamarin.HasSort t (sig.acSort f)) :
    ∃ u, Tamarin.ACRepresentation.decode f (Tamarin.ACRepresentation.flatten f t) = some u ∧
      Tamarin.EquivB u t ∧ Tamarin.HasSort u (sig.acSort f) :=
  Tamarin.ACRepresentation.flatten_typed_correct f t h

/-- Fixed-width conversion preserves the entire reference tree, and failure
means exactly that an ID or arity is unrepresentable. -/
theorem Tamarin.referenceWordPacking_correct (t : Tamarin.NumericTerm) (w : Tamarin.WordTerm) :
    Tamarin.WordEncoding.term t = some w ↔ w.toNumeric = t :=
  Tamarin.WordEncoding.term_iff t w

theorem Tamarin.referenceWordPacking_failure (t : Tamarin.NumericTerm) :
    Tamarin.WordEncoding.term t = none ↔ ¬ Tamarin.WordEncoding.Fits t :=
  Tamarin.WordEncoding.term_none_iff t

theorem Tamarin.referenceSignatureTable_roundTrip (table : Tamarin.SignatureTable)
    (ht : table.Fits) (t : Tamarin.Term table.signature) (s : Tamarin.SortId)
    (hs : Tamarin.HasSort t s) (hv : ∀ v, t.Occurs v → v.id < UInt64.size) :
    ∃ w, Tamarin.WordEncoding.encode table.encoding t = some w ∧
      Tamarin.WordEncoding.decode table.encoding s w = some t :=
  table.word_roundTrip ht t s hs hv
