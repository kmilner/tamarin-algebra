import TamarinAlgebra.Core.Commutative

/-! A binary application of an AC operator admits commutative alignment when
both terms on either side always contribute one factor. Nonempty AC products
force the opposite two terms to contribute exactly one factor each as well. -/
namespace TamarinAlgebra.AtomicACPair
open Cancellation
variable {sig : Signature}

def Atomic (f : sig.ACSym) (t : Term sig) : Prop :=
  ∀ σ : Substitution sig, flatten f (σ.apply t) = [classOf (σ.apply t)]

private theorem factor_nonempty (f : sig.ACSym) (t : Term sig) : flatten f t ≠ [] := by
  intro he
  have h := fold_flatten f t
  rw [he] at h; cases h

private theorem singleton_of_length {f : sig.ACSym} {t : Term sig} (length : (flatten f t).length = 1) :
    flatten f t = [classOf t] := by
  obtain ⟨w, he⟩ := List.length_eq_one_iff.mp length
  have h := fold_flatten f t
  rw [he] at h
  exact he.trans (congrArg (fun a => [a]) (Option.some.inj h))

private theorem align_classes {a b c d : Term sig}
    (h : [classOf a,classOf b].Perm [classOf c,classOf d]) :
    (EquivB a c ∧ EquivB b d) ∨ (EquivB a d ∧ EquivB b c) := by
  have hm := h.mem_iff.mp (List.mem_cons_self ..)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ha | ha
  · have last : [classOf b].Perm [classOf d] := List.Perm.cons_inv (ha ▸ h)
    exact Or.inl ⟨Quotient.exact ha, Quotient.exact (List.cons.inj (List.perm_singleton.mp last)).1⟩
  · have rev := h.trans (List.Perm.swap (classOf d) (classOf c) [])
    have last : [classOf b].Perm [classOf c] := List.Perm.cons_inv (ha ▸ rev)
    exact Or.inr ⟨Quotient.exact ha, Quotient.exact (List.cons.inj (List.perm_singleton.mp last)).1⟩

/-- Invert an equation when the two factors on the left are indivisible.
The terms on the right can have any head and can contain further AC terms. -/
theorem equiv_iff (f : sig.ACSym) (a b c d : Term sig)
    (ha : flatten f a = [classOf a]) (hb : flatten f b = [classOf b]) :
    EquivB (.ac f a b) (.ac f c d) ↔
      (EquivB a c ∧ EquivB b d) ∨ (EquivB a d ∧ EquivB b c) := by
  constructor
  · intro he
    have hp := flatten_equiv f he
    rw [flatten_ac, flatten_ac, ha, hb] at hp
    have len := hp.length_eq
    have sum : 2 = (flatten f c).length + (flatten f d).length := by simpa using len
    have hc := List.length_pos_iff.mpr (factor_nonempty f c)
    have hd := List.length_pos_iff.mpr (factor_nonempty f d)
    rw [singleton_of_length (f := f) (t := c) (by omega),
      singleton_of_length (f := f) (t := d) (by omega)] at hp
    exact align_classes hp
  · rintro (⟨ac,bd⟩ | ⟨ad,bc⟩)
    · exact .ac_congr f ac bd
    · exact (EquivB.ac_congr f ad bc).trans (.ac_swap f _ _)

end TamarinAlgebra.AtomicACPair
