import TamarinAlgebra.Variants.Check.CheckedVariantAgreement
import TamarinAlgebra.Variants.Narrowing.CompleteNarrowing
import TamarinAlgebra.Variants.Narrowing.FrontierWork

/-! A finite family can be complete while specializing two of its rows to
the same input gives distinct normal values. Re-open the right row even
for self-overlap, unify all input images, and check the two result terms
on every surviving ordinary unifier. -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting MaudeOperations VariantJoin RootNarrowing ReferenceVariantFrontier
variable {s : Signature} {n : Nat} {rs : List (Equation s)}

def UniqueValues (R : Root s) (q : List (Term s)) : Prop :=
  ∀ ρ : Substitution s, Normalized R ρ → ∀ xs ys,
    Aligned (fun t u => NormalForm R (ρ.apply t) u) q xs →
    Aligned (fun t u => NormalForm R (ρ.apply t) u) q ys → Aligned EquivB xs ys

structure Reply (R : Root s) (q : List (Term s)) (rows : List (Variant s)) : Prop
    extends VariantReply R q [] rows where
  unique : UniqueValues R q

private def variables {I : Type} (keys : List I) (p : State s I) :=
  (p.value () :: keys.map p.input).flatMap Term.variables

private theorem variables_iff {I : Type} (keys : List I) (allKeys : ∀ i, i ∈ keys) (p : State s I) (v) :
    v ∈ variables keys p ↔ p.Uses v := by
  simp [variables,Row.Uses,List.mem_flatMap,allKeys]
  constructor
  · rintro (h | ⟨t,⟨i,rfl⟩,h⟩)
    · exact .inr ⟨(),h⟩
    · exact .inl ⟨i,h⟩
  · rintro (⟨i,h⟩ | ⟨⟨⟩,h⟩)
    · exact .inr ⟨_,⟨i,rfl⟩,h⟩
    · exact .inl h

private def names {I : Type} (keys : List I) (p q : State s I) :=
  FreshAnswer.freshPermutation (variables keys q) (variables keys p) (Substitution.identity (sig := s))

private def opened {I : Type} (keys : List I) (p q : State s I) : State s I :=
  let rename := ((names keys p q).subst s).apply
  ⟨fun i => rename (q.input i),fun i => rename (q.value i)⟩

private theorem disjoint {I : Type} (ks : List I) (allKeys : ∀ i, i ∈ ks) (p q : State s I)
    (v) (left : p.Uses v) (right : (opened ks p q).Uses v) : False := by
  let π := names ks p q
  have away (t : Term s) (inside : ∀ w, t.Occurs w → q.Uses w)
      (occur : ((π.subst s).apply t).Occurs v) : False := by
    obtain ⟨w,hw,rfl⟩ := (Term.occurs_rename t π.forward v).mp occur
    have mem := (variables_iff ks allKeys q w).mpr (inside w hw)
    have hit : w ∈ FreshAnswer.rangeVariables (variables ks q) (Substitution.identity (sig := s)) :=
      List.mem_flatMap.mpr ⟨w,mem,by simp [Substitution.identity,Term.variables]⟩
    exact FreshAnswer.renaming_avoids _ (variables ks p) _ w hit
      (List.mem_append_left _ ((variables_iff ks allKeys p _).mpr left))
  rcases right with ⟨i,h⟩|⟨i,h⟩
  · exact away _ (fun w hw => .inl ⟨i,hw⟩) h
  · exact away _ (fun w hw => .inr ⟨i,hw⟩) h

variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private def differentImpossible (rs : List (Equation s)) (fuel : Nat) (a b : Term s) :=
  FrontierWork.admits rs [a,b] (fuel+1) &&
    (ReferenceMatching.equal a b || !(ReferenceReduction.successors rs a).isEmpty ||
      !(ReferenceReduction.successors rs b).isEmpty)

private theorem sameIfNormal (bound : ReferenceReduction.Bound rs) (fuel : Nat) (a b : Term s)
    (ok : differentImpossible rs fuel a b) (na : Normal (ruleRoot rs) a) (nb : Normal (ruleRoot rs) b) : EquivB a b := by
  have no (t : Term s) (norm : Normal (ruleRoot rs) t) : (ReferenceReduction.successors rs t).isEmpty = true := by
    apply List.isEmpty_iff.mpr
    exact List.eq_nil_iff_forall_not_mem.mpr (fun u hu => norm u ((ReferenceReduction.exactSteps _ bound ..).mp ⟨u,hu,.refl _⟩))
  exact (ReferenceMatching.equal_iff ..).mp (by simpa [differentImpossible,no _ na,no _ nb] using (Bool.and_eq_true_iff.mp ok).2)

/-- The variables of a term that occur below a commutative or AC operator. -/
private def branching : Term s → List Variable
  | .var _ | .atom _ => []
  | .free _ xs => (List.ofFn fun i => branching (xs i)).flatten
  | .comm _ a b | .ac _ a b => a.variables ++ b.variables

/-- Unify the inputs of two rows and compare their values on every unifier.
Before the unifier runs, the work is bounded twice. The positions of the
problem, an AC product of `k` operands counting `2 ^ k`, are at most
`64 * (fuel + 1)` (`FrontierWork.admits`). And with `b` the distinct variables
below a commutative or AC operator, which can make the unifier branch, and `f`
the other distinct variables, which cannot, `5 ^ min 12 b * 2 ^ min 28 f` is
at most `1024 * (fuel + 1)`: a variable that can branch is charged 5, as
every variable was before, and any other variable 2. A problem with `b = 0` is
syntactic and has at most one most general unifier. For `fuel < 238418` every pair the former charge
`5 ^ min 12 (b + f)` admitted is admitted. -/
private def checkPair {I : Type} (rs : List (Equation s)) (fuel : Nat) (ks : List I) (p q : State s I) :=
  let r := opened ks p q
  let problem := VariantJoin.problem p r ks []
  let keep := [p.value (),r.value ()].flatMap Term.variables
  let u := MixedUnification.verified (s := s)
  let fields := problem.variables.eraseDups.length
  let branches := (problem.flatMap fun e => branching e.lhs ++ branching e.rhs).eraseDups.length
  (determined ks p q fuel).val ||
    (5 ^ min 12 branches * 2 ^ min 28 (fields - branches) ≤ 1024 * (fuel+1) &&
    FrontierWork.admits [] (problem.flatMap fun e => [e.lhs,e.rhs]) (fuel+1)) &&
    (u.solve problem trivial keep).all fun μ =>
      differentImpossible rs fuel (μ.apply (p.value ())) (μ.apply (r.value ()))

private theorem pair_correct {I : Type} (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (fuel : Nat) (ks : List I) (allKeys : ∀ i, i ∈ ks)
    (p q : State s I) (ok : checkPair rs fuel ks p q) : CompatibleValues (ruleRoot rs) p q := by
  rcases Bool.or_eq_true_iff.mp ok with known | ok
  · exact ((determined ks p q fuel).property known).agrees.compatible
  let r := opened ks p q
  let u := MixedUnification.verified (s := s)
  let problem := VariantJoin.problem p r ks []
  let keep := [p.value (),r.value ()].flatMap Term.variables
  let answers := u.solve problem trivial keep
  apply compatible_of_csu vars p q r ⟨names ks p q,fun _ => .refl _,fun _ => .refl _⟩ (disjoint ks allKeys p q)
    ks allKeys answers (u.correct ..)
  · intro μ hm
    apply Reserves.of_scoped (u.domain _ trivial _ μ hm) (u.fresh _ trivial _ μ hm)
    exact fun w hw => by simpa [keep,List.mem_flatMap,Observed] using hw.1
  · intro μ hm normal
    exact sameIfNormal bound fuel _ _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 μ hm)
      (normal.2 (.inl ())) (normal.2 (.inr ()))

private def coordinate (keys : List Variable) (p : Point s n) (i : Fin n) : State s (Key keys) :=
  ⟨(p.row keys).input,fun _ => p.value i⟩

def compatible (rs : List (Equation s)) (fuel : Nat) (keys : List Variable) (points : List (Point s n)) :=
  n * points.length * points.length ≤ 256 * (fuel+1) &&
    points.all fun p => points.all fun q => (List.finRange n).all fun i =>
    checkPair rs fuel keys.attach (coordinate keys p i) (coordinate keys q i)

theorem unique_of_checked (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (query : Fin n → Term s) (fuel : Nat) (points : List (Point s n))
    (family : CompleteVariants (ruleRoot rs) (List.ofFn query) (points.map (Point.answer · (keysOf query))))
    (ok : compatible rs fuel (keysOf query) points) : UniqueValues (ruleRoot rs) (List.ofFn query) := by
  let keys := keysOf query
  intro ρ nρ xs ys left right
  obtain ⟨a,rfl,normA⟩ := read_aligned query xs left
  obtain ⟨b,rfl,normB⟩ := read_aligned query ys right
  have getRow (endpoints : Fin n → Term s)
      (nf : ∀ i, NormalForm (ruleRoot rs) (ρ.apply (query i)) (endpoints i)) :
      ∃ p ∈ points, ∀ i, Denotes (ruleRoot rs) (coordinate keys p i) (fun j => ρ.image j.val)
        (fun _ => endpoints i) := by
    obtain ⟨_,mem,δ,nδ,hit,values⟩ := family.2 ρ nρ _ (alignedFn query endpoints nf)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    refine ⟨p,hp,fun i => ⟨δ,nδ,fun j => ?_,fun _ => ?_⟩⟩
    · have h := hit j.val ((observed query j.val).mp j.property)
      change EquivB _ (δ.apply (((p.row keys).project (fun k => p.assignment.sorted k.val)).image j.val)) at h
      rwa [(p.row keys).project_key (fun k => p.assignment.sorted k.val) j] at h
    · exact VariantSaturation.atFn endpoints p.value values i
  obtain ⟨p,hp,pa⟩ := getRow a normA
  obtain ⟨q,hq,qb⟩ := getRow b normB
  apply alignedFn
  intro i
  have good := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p hp) q hq) i (List.mem_finRange _)
  exact pair_correct bound vars fuel _ (List.mem_attach keys) _ _ good _ _ _ (fun j => nρ j.val)
    (normA i).2.1 (normB i).2.1 (pa i) (qb i)

end TamarinAlgebra.CheckedVariants

/-! ## Failures of `compatible` that no budget changes

Diagnostics only: `compatibleRefuted` names a pair of rows whose values
`determined` does not relate at any depth (`determined_of_refuted`) and whose
inputs have a unifier giving distinct irreducible values; `compatible` then
fails at every budget (`compatible_of_refuted`). -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting MaudeOperations VariantJoin RootNarrowing ReferenceVariantFrontier
variable {s : Signature} {n : Nat}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private def pairRefuted {I : Type} (rs : List (Equation s)) (ks : List I) (p q : State s I) : Bool :=
  let r := opened ks p q
  let problem := VariantJoin.problem p r ks []
  let keep := [p.value (),r.value ()].flatMap Term.variables
  let u := MixedUnification.verified (s := s)
  determinedRefuted ks p q &&
    (u.solve problem trivial keep).any fun μ =>
      let a := μ.apply (p.value ())
      let b := μ.apply (r.value ())
      !(ReferenceMatching.equal a b || !(ReferenceReduction.successors rs a).isEmpty ||
        !(ReferenceReduction.successors rs b).isEmpty)

private theorem checkPair_of_refuted {I : Type} {rs : List (Equation s)} {ks : List I} {p q : State s I}
    (h : pairRefuted rs ks p q) (fuel : Nat) : checkPair rs fuel ks p q = false := by
  unfold pairRefuted at h
  unfold checkPair
  dsimp only at h ⊢
  obtain ⟨refuted, found⟩ := Bool.and_eq_true_iff.mp h
  rw [determined_of_refuted refuted fuel, Bool.false_or]
  obtain ⟨μ, mem, hμ⟩ := List.any_eq_true.mp found
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.all_eq_false.mpr
  refine ⟨μ, mem, ?_⟩
  unfold differentImpossible
  simp only [Bool.not_eq_true'] at hμ
  simp [hμ]

/-- Two rows of `points` whose values differ, at some coordinate, on an
instance of their inputs, which no budget changes. -/
def compatibleRefuted (rs : List (Equation s)) (keys : List Variable) (points : List (Point s n)) : Bool :=
  points.any fun p => points.any fun q => (List.finRange n).any fun i =>
    pairRefuted rs keys.attach (coordinate keys p i) (coordinate keys q i)

theorem compatible_of_refuted {rs : List (Equation s)} {keys : List Variable} {points : List (Point s n)}
    (h : compatibleRefuted rs keys points) (fuel : Nat) : compatible rs fuel keys points = false := by
  unfold compatibleRefuted at h
  unfold compatible
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
  apply Bool.and_eq_false_iff.mpr
  right
  have bad := checkPair_of_refuted h fuel
  apply List.all_eq_false.mpr
  refine ⟨p, hp, ?_⟩
  simp only [Bool.not_eq_true, List.all_eq_false]
  exact ⟨q, hq, i, hi, bad⟩

end TamarinAlgebra.CheckedVariants
