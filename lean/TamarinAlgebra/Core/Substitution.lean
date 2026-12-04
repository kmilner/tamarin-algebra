import TamarinAlgebra.Core.Algebra
import TamarinAlgebra.Spec.Substitution

/-!
# Facts about substitutions

The definitions are in `Spec/Substitution.lean`.
-/

namespace TamarinAlgebra

namespace Substitution
variable {sig : Signature}

/-- A variable in an instantiated term comes from the image of an input variable. -/
theorem occurs_in_image (σ : Substitution sig) (t : Term sig) (w : Variable)
    (h : (σ.apply t).Occurs w) : ∃ x, t.Occurs x ∧ (σ.image x).Occurs w := by
  induction t with
  | var n => exact ⟨n, rfl, h⟩
  | atom => exact False.elim h
  | free f args ih =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨x, hx, hw⟩ := ih i hi
    exact ⟨x, ⟨i, hx⟩, hw⟩
  | ac _ _ _ ia ib | comm _ _ _ ia ib =>
    rcases h with h | h
    · obtain ⟨x, hx, hw⟩ := ia h
      exact ⟨x, Or.inl hx, hw⟩
    · obtain ⟨x, hx, hw⟩ := ib h
      exact ⟨x, Or.inr hx, hw⟩

@[simp] theorem apply_identity (t : Term sig) : identity.apply t = t :=
  Term.subst_id t

theorem apply_compose (δ σ : Substitution sig) (t : Term sig) :
    (compose δ σ).apply t = δ.apply (σ.apply t) :=
  (Term.subst_comp δ.image σ.image t).symm

theorem instanceOn_refl (observed : Variable → Prop) (σ : Substitution sig) :
    InstanceOn observed σ σ := by
  refine ⟨identity, ?_⟩
  intro v _
  change EquivB (σ.image v) (identity.apply (σ.image v))
  rw [apply_identity]
  exact .refl _

theorem instanceOn_trans (observed : Variable → Prop)
    {ρ σ τ : Substitution sig}
    (h : InstanceOn observed ρ σ) (k : InstanceOn observed σ τ) :
    InstanceOn observed ρ τ := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨ε, hε⟩ := k
  refine ⟨compose δ ε, ?_⟩
  intro v hv
  have first := hδ v hv
  have second := (hε v hv).subst δ.image
  change EquivB (σ.image v |>.subst δ.image)
    ((ε.apply (τ.image v)).subst δ.image) at second
  change EquivB (ρ.image v) ((compose δ ε).apply (τ.image v))
  rw [apply_compose]
  exact .trans first second

end Substitution
end TamarinAlgebra
