import TamarinAlgebra.Variants.Check.CheckedVariantAgreement
import TamarinAlgebra.Variants.Narrowing.CompleteNarrowing
import TamarinAlgebra.Variants.Narrowing.FrontierWork
import TamarinAlgebra.Core.Work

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

/-- The values of two rows that agree whenever both are normal: equal modulo
the C and AC laws, or one of them reducible. -/
private def sameOrReducible (rs : List (Equation s)) (a b : Term s) : Bool :=
  ReferenceMatching.equal a b || !(ReferenceReduction.successors rs a).isEmpty ||
    !(ReferenceReduction.successors rs b).isEmpty

private theorem sameIfNormal (bound : ReferenceReduction.Bound rs) (a b : Term s)
    (ok : sameOrReducible rs a b) (na : Normal (ruleRoot rs) a) (nb : Normal (ruleRoot rs) b) : EquivB a b := by
  have no (t : Term s) (norm : Normal (ruleRoot rs) t) : (ReferenceReduction.successors rs t).isEmpty = true := by
    apply List.isEmpty_iff.mpr
    exact List.eq_nil_iff_forall_not_mem.mpr (fun u hu => norm u ((ReferenceReduction.exactSteps _ bound ..).mp ⟨u,hu,.refl _⟩))
  exact (ReferenceMatching.equal_iff ..).mp (by simpa [sameOrReducible,no _ na,no _ nb] using ok)

/-- `sameOrReducible`, charging the work of computing the successors. -/
private def differentImpossible (rs : List (Equation s)) (a b : Term s) :
    Work {ok : Bool // ok = sameOrReducible rs a b} := do
  Work.charge (FrontierWork.cost rs [a,b])
  pure ⟨sameOrReducible rs a b, rfl⟩

/-- The variables of a term that occur below a commutative or AC operator. -/
private def branching : Term s → List Variable
  | .var _ | .atom _ => []
  | .free _ xs => (List.ofFn fun i => branching (xs i)).flatten
  | .comm _ a b | .ac _ a b => a.variables ++ b.variables

private theorem pair_correct {I : Type} (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (ks : List I) (allKeys : ∀ i, i ∈ ks)
    (p q : State s I)
    (ok : (MixedUnification.verified.solve (VariantJoin.problem p (opened ks p q) ks []) trivial
      ([p.value (),(opened ks p q).value ()].flatMap Term.variables)).all fun μ =>
        sameOrReducible rs (μ.apply (p.value ())) (μ.apply ((opened ks p q).value ()))) :
    CompatibleValues (ruleRoot rs) p q := by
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
    exact sameIfNormal bound _ _ (List.all_eq_true.mp ok μ hm)
      (normal.2 (.inl ())) (normal.2 (.inr ()))

/-- Whether the values of two rows agree on every common instance of their
inputs: the inputs determine both values (`determined`), or the values agree
on every unifier of the inputs (one of them reducible, or equal). Before the
unifier runs it charges the work of the problem twice: its positions, an AC
product of `k` operands counting `2 ^ k` (`FrontierWork.cost`), and, with `b`
the distinct variables below a commutative or AC operator, which can make the
unifier branch, and `f` the other distinct variables, which cannot,
`5 ^ min 12 b * 2 ^ min 28 f`. A problem with `b = 0` is syntactic and has at
most one most general unifier. -/
private def checkPair {I : Type} (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (ks : List I) (allKeys : ∀ i, i ∈ ks)
    (p q : State s I) : Work {ok : Bool // ok → CompatibleValues (ruleRoot rs) p q} :=
  if known : (determined ks p q).val then
    pure ⟨true,fun _ => ((determined ks p q).property known).agrees.compatible⟩
  else do
    let r := opened ks p q
    let problem := VariantJoin.problem p r ks []
    let keep := [p.value (),r.value ()].flatMap Term.variables
    let fields := problem.variables.eraseDups.length
    let branches := (problem.flatMap fun e => branching e.lhs ++ branching e.rhs).eraseDups.length
    Work.charge (5 ^ min 12 branches * 2 ^ min 28 (fields - branches))
    Work.charge (FrontierWork.cost [] (problem.flatMap fun e => [e.lhs,e.rhs]))
    let ⟨ok,same⟩ ← Work.allEq (MixedUnification.verified.solve problem trivial keep) fun μ =>
      differentImpossible rs (μ.apply (p.value ())) (μ.apply (r.value ()))
    pure ⟨ok,fun yes => pair_correct bound vars ks allKeys p q (same ▸ yes)⟩

private def coordinate (keys : List Variable) (p : Point s n) (i : Fin n) : State s (Key keys) :=
  ⟨(p.row keys).input,fun _ => p.value i⟩

/-- The values of every two rows of `points` agree at each coordinate on every
common instance of their inputs (`checkPair`). It charges one unit for each
pair of rows at each coordinate, and then the work of each pair. -/
def compatible (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (keys : List Variable) (points : List (Point s n)) :
    Work {ok : Bool // ok → ∀ p ∈ points, ∀ q ∈ points, ∀ i ∈ List.finRange n,
      CompatibleValues (ruleRoot rs) (coordinate keys p i) (coordinate keys q i)} := do
  Work.charge (n * points.length * points.length)
  Work.allP points fun p => Work.allP points fun q => Work.allP (List.finRange n) fun i =>
    checkPair bound vars keys.attach (List.mem_attach keys) (coordinate keys p i) (coordinate keys q i)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem unique_of_checked (query : Fin n → Term s) (points : List (Point s n))
    (family : CompleteVariants (ruleRoot rs) (List.ofFn query) (points.map (Point.answer · (keysOf query))))
    (ok : ∀ p ∈ points, ∀ q ∈ points, ∀ i ∈ List.finRange n,
      CompatibleValues (ruleRoot rs) (coordinate (keysOf query) p i) (coordinate (keysOf query) q i)) :
    UniqueValues (ruleRoot rs) (List.ofFn query) := by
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
  exact ok p hp q hq i (List.mem_finRange _) _ _ _ (fun j => nρ j.val)
    (normA i).2.1 (normB i).2.1 (pa i) (qb i)

end TamarinAlgebra.CheckedVariants
