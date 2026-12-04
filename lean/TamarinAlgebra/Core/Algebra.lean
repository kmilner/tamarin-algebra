import Std
import TamarinAlgebra.Spec.Algebra

/-!
# Facts about terms and equality modulo B

The definitions are in `Spec/Algebra.lean`. Here: substitution by the
identity and composition of substitutions on terms, and that `EquivB` keeps
the variables of a term and is preserved by substitution.

`ACRepresentation.lean` proves the folding, flattening and permutation laws of
AC products; the Rust adapter still needs to be connected to them.
-/
namespace TamarinAlgebra

namespace Term
variable {sig : Signature}

@[simp] theorem subst_id (t : Term sig) : subst Term.var t = t := by
  induction t with
  | var v => rfl
  | atom a => rfl
  | free f args ih => simp only [subst]; congr; funext i; exact ih i
  | comm f a b ha hb => simp only [subst, ha, hb]
  | ac f a b ha hb => simp only [subst, ha, hb]

theorem subst_comp (δ σ : Variable → Term sig) (t : Term sig) :
    subst δ (subst σ t) = subst (fun v => subst δ (σ v)) t := by
  induction t with
  | var v => rfl
  | atom a => rfl
  | free f args ih => simp only [subst]; congr; funext i; exact ih i
  | comm f a b ha hb => simp only [subst, ha, hb]
  | ac f a b ha hb => simp only [subst, ha, hb]

end Term

/-- C and AC equivalence preserves which variables occur in a term. -/
theorem EquivB.occurs_iff {sig : Signature} {a b : Term sig} (h : EquivB a b) (w : Variable) :
    a.Occurs w ↔ b.Occurs w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | free _ _ _ _ ih => exact exists_congr (fun i => ih i)
  | comm_congr _ _ _ ih ik | ac_congr _ _ _ ih ik => exact or_congr ih ik
  | comm_swap | ac_swap => exact or_comm
  | ac_assoc => exact or_assoc

/-- Applying the same substitution respects B-equivalence. -/
theorem EquivB.subst {sig : Signature} {a b : Term sig} (h : EquivB a b)
    (σ : Variable → Term sig) : EquivB (a.subst σ) (b.subst σ) := by
  induction h with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ha hb => exact .trans ha hb
  | free f a b _ ih => exact .free f _ _ ih
  | comm_congr f _ _ ha hb => exact .comm_congr f ha hb
  | ac_congr f _ _ ha hb => exact .ac_congr f ha hb
  | comm_swap f a b => exact .comm_swap f _ _
  | ac_swap f a b => exact .ac_swap f _ _
  | ac_assoc f a b c => exact .ac_assoc f _ _ _

/-- Substitution depends only on the variables occurring in the term. -/
theorem Term.subst_equiv {sig : Signature} (σ τ : Variable → Term sig)
    (t : Term sig) :
    (∀ v, t.Occurs v → EquivB (σ v) (τ v)) →
      EquivB (t.subst σ) (t.subst τ) := by
  induction t with
  | var v => intro h; exact h v rfl
  | atom a => intro _; exact .refl _
  | free f args ih =>
    intro h
    exact .free f _ _ (fun i => ih i (fun v hv => h v ⟨i, hv⟩))
  | comm f a b ha hb =>
    intro h
    exact .comm_congr f (ha (fun v hv => h v (Or.inl hv)))
      (hb (fun v hv => h v (Or.inr hv)))
  | ac f a b ha hb =>
    intro h
    exact .ac_congr f (ha (fun v hv => h v (Or.inl hv)))
      (hb (fun v hv => h v (Or.inr hv)))

end TamarinAlgebra
