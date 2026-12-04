import TamarinAlgebra.Core.AtomicACPair
import TamarinAlgebra.Core.ACPivot
import TamarinAlgebra.Variants.StableVariants
import TamarinAlgebra.Variants.Join.VariantJoinRenaming
import TamarinAlgebra.Theory.DH.DHProduct

/-! An AC root may be exposed by reassociation. With two indivisible,
normal factors, every rewrite is at the root of a representative of the
whole pair. An ordinary sorted unifier can refute the possibility of this
rewrite under every caller substitution, including ones identifying names. -/
namespace TamarinAlgebra.Rewriting.ACUnifierExclusion
open ConstructorVariants Cancellation
variable {s : Signature} {R : Root s}

/-- Operands of every B-equivalent binary representative can only have
exchanged places, up to equivalence within the operands. -/
private theorem aligned_normal {f : s.ACSym} {a b c d : Term s}
    (ha : flatten f a = [classOf a]) (hb : flatten f b = [classOf b])
    (na : Normal R a) (nb : Normal R b) (e : EquivB (.ac f a b) (.ac f c d)) :
    Normal R c ∧ Normal R d := by
  rcases (AtomicACPair.equiv_iff f a b c d ha hb).mp e with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact ⟨(normal_equiv _ ac).mp na,(normal_equiv _ bd).mp nb⟩
  · exact ⟨(normal_equiv _ bc).mp nb,(normal_equiv _ ad).mp na⟩

theorem pair_step_iff {f : s.ACSym} {a b u : Term s}
    (ha : flatten f a = [classOf a]) (hb : flatten f b = [classOf b])
    (na : Normal R a) (nb : Normal R b) :
    StepModulo R (.ac f a b) u ↔ ∃ v w, EquivB (.ac f a b) v ∧ R v w ∧ EquivB w u := by
  constructor
  · rintro ⟨v,w,eq,step,out⟩
    cases step with
    | root r => exact ⟨_,_,eq,r,out⟩
    | free | comm_left | comm_right => cases eq.head_eq
    | ac_left g c st =>
      obtain rfl := Head.ac.inj eq.head_eq
      exact False.elim ((aligned_normal ha hb na nb eq).1 _ ⟨_,_,.refl _,st,.refl _⟩)
    | ac_right g c st =>
      obtain rfl := Head.ac.inj eq.head_eq
      exact False.elim ((aligned_normal ha hb na nb eq).2 _ ⟨_,_,.refl _,st,.refl _⟩)
  · rintro ⟨v,w,e,r,h⟩
    exact ⟨v,w,e,.root r,h⟩

/-- A rule and a subject have independent scopes. Freshen all occurrences
of each local rule variable together; an implementation may also rebuild
and reorder either term modulo B before ordinary unification. -/
structure Refuted (subject lhs : Term s) : Prop where
  certified : ∃ (π : VariablePermutation) (l r : Term s),
    (∀ v, ((π.subst s).apply lhs).Occurs v → ¬subject.Occurs v) ∧
    EquivB subject l ∧ EquivB ((π.subst s).apply lhs) r ∧ CompleteSet [⟨l,r⟩] []

theorem Refuted.incompatible {subject lhs : Term s} (miss : Refuted subject lhs)
    (ρ τ : Substitution s) : ¬EquivB (ρ.apply subject) (τ.apply lhs) := by
  obtain ⟨π,l,r,apart,ql,pr,no⟩ := miss.certified
  let η := τ.compose (π.inverse.subst s)
  let joint := VariantJoin.choose subject.Occurs ρ η
  have query : joint.apply subject = ρ.apply subject :=
    (VariantJoin.choose_apply _ _ _ _).1 (fun _ h => h)
  have rule : joint.apply ((π.subst s).apply lhs) = τ.apply lhs := by
    rw [(VariantJoin.choose_apply _ _ _ _).2 apart]
    simp only [η,Substitution.apply_compose,π.inverse_apply]
  intro same
  apply (complete_empty_iff _).mp no
  refine ⟨joint,?_⟩
  intro e h; obtain rfl := List.mem_singleton.mp h
  exact (ql.subst joint.image).symm.trans ((query ▸ rule ▸ same).trans (pr.subst joint.image))

private theorem positive (f : s.ACSym) (a : Term s) : 0 < (flatten f a).length := by
  have fold := fold_flatten f a
  cases eq : flatten f a with
  | nil => rw [eq] at fold; contradiction
  | cons => simp

/-- AC has no unit, so substitution cannot lower the top-level factor count. -/
theorem factor_lower_bound (f : s.ACSym) (t : Term s) (τ : Substitution s) :
    (flatten f t).length ≤ (flatten f (τ.apply t)).length := by
  induction t with
  | ac g a b ia ib =>
    by_cases e : f = g
    · subst g
      change _ ≤ (flatten f (.ac f (τ.apply a) (τ.apply b))).length
      simp only [flatten_ac,List.length_append]; exact Nat.add_le_add ia ib
    · simp [Substitution.apply,Term.subst,flatten,e]
  | var v => exact positive f (τ.image v)
  | atom | free | comm => exact Nat.le_refl _

theorem pairAt (rules : List (Equation s)) (apps : ∀ r ∈ rules, Application r.lhs)
    (f : s.ACSym) (a b : Term s) (ρ : Substitution s)
    (ha : flatten f (ρ.apply a) = [classOf (ρ.apply a)])
    (hb : flatten f (ρ.apply b) = [classOf (ρ.apply b)])
    (na : Normal (ruleRoot rules) (ρ.apply a)) (nb : Normal (ruleRoot rules) (ρ.apply b))
    (bucket : ∀ r ∈ rules, head r.lhs = .ac f →
      2 < (flatten f r.lhs).length ∨ Refuted (.ac f a b) r.lhs) :
    Normal (ruleRoot rules) (ρ.apply (.ac f a b)) := by
  intro u step
  obtain ⟨v,w,e,⟨r,mem,τ,rfl,_⟩,_⟩ := (pair_step_iff ha hb na nb).mp step
  rcases bucket r mem ((instance_head r (apps r mem) τ).symm.trans e.head_eq.symm) with large|no
  · have size := (flatten_equiv f e).length_eq
    rw [flatten_ac,ha,hb] at size
    simp only [List.singleton_append,List.length_cons,List.length_nil] at size
    have := factor_lower_bound f r.lhs τ
    omega
  · exact no.incompatible ρ τ e

theorem pairStable (rules : List (Equation s)) (apps : ∀ r ∈ rules, Application r.lhs)
    (f : s.ACSym) (a b : Term s) (ha : AtomicACPair.Atomic f a) (hb : AtomicACPair.Atomic f b)
    (na : StableVariants.Stable (ruleRoot rules) a) (nb : StableVariants.Stable (ruleRoot rules) b)
    (bucket : ∀ r ∈ rules, head r.lhs = .ac f →
      2 < (flatten f r.lhs).length ∨ Refuted (.ac f a b) r.lhs) :
    StableVariants.Stable (ruleRoot rules) (.ac f a b) :=
  fun ρ hn => pairAt rules apps f a b ρ (ha ρ) (hb ρ) (na ρ hn) (nb ρ hn) bucket

end TamarinAlgebra.Rewriting.ACUnifierExclusion
