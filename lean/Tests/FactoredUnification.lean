import Std.Data.HashMap.Lemmas
import TamarinAlgebra.Runtime

namespace TamarinAlgebra.FactoredUnificationTests
open FactoredUnification

private def x : Variable := ⟨0, .msg⟩
private def y : Variable := ⟨1, .msg⟩
private def z : Variable := ⟨2, .msg⟩

variable {sig : Signature}

private def residual : Problem sig := [⟨.var z, .var z⟩]
private def original : Problem sig := ⟨.var x, .var y⟩ :: residual
private def factor : Substitution sig := .binding x (.var y) (.var y)
private def arm : Substitution sig := .binding z (.var y) (.var y)

private theorem trace : Trace (original (sig := sig)) .identity residual factor :=
  .bind x (.var y) (.var y) (by change x ≠ y; decide) residual .identity

private theorem observes (v : Variable) : (residual (sig := sig)).Occurs v ↔ v = z := by
  simp [residual, Problem.Occurs, Term.Occurs]

/-- z ↦ y represents every solution of z = z when y is available as a witness. -/
private theorem residual_correct : (Outcome.complete [arm (sig := sig)]).CorrectIn residual [] := by
  constructor
  · constructor
    · intro σ _ e he
      obtain rfl : e = ⟨.var z, .var z⟩ := List.mem_singleton.mp he
      exact .refl _
    · intro ρ _
      refine ⟨arm, List.mem_singleton_self _, Substitution.binding y (ρ.image z) (ρ.sorted z), ?_⟩
      intro v hv
      obtain rfl := (observes v).mp hv
      exact .refl _
  · intro σ hσ v hv
    obtain rfl : σ = arm := List.mem_singleton.mp hσ
    exact Substitution.binding_image_other _ _ _ _ (fun hz => hv ((observes v).mpr hz))
  · intro _ _ _ _ _ _ _ hin
    exact List.not_mem_nil hin

/-- The factor retains y after y has disappeared from the residual. If the
residual picks y as its witness for z, the only composed arm forces y = z.
The original solution x ↦ y leaves z independent. -/
example : Factoring (original (sig := sig)) residual factor ∧
    Scope (original (sig := sig)).Occurs residual (factor (sig := sig)) ∧
    (Outcome.complete [arm (sig := sig)]).CorrectIn residual [] ∧
    ¬ Protected original residual (factor (sig := sig)) [] ∧
    ¬ Covers original [arm.compose (factor (sig := sig))] := by
  refine ⟨trace.factoring, trace.original_scope, residual_correct, ?_, ?_⟩
  · intro protectedVars
    have := protectedVars x ⟨_, List.mem_cons_self, Or.inl rfl⟩ y rfl
      (fun h => (by decide : y ≠ z) ((observes y).mp h))
    exact List.not_mem_nil this
  · intro covers
    have solves : original.Solves (factor (sig := sig)) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact .refl _
      · obtain rfl : e = ⟨.var z, .var z⟩ := List.mem_singleton.mp he
        exact .refl _
    obtain ⟨σ, hσ, δ, agrees⟩ := covers factor solves
    obtain rfl : σ = arm.compose factor := List.mem_singleton.mp hσ
    have hy : EquivB (.var y) (δ.image y) :=
      agrees y ⟨_, List.mem_cons_self, Or.inr rfl⟩
    have hz : EquivB (.var z) (δ.image y) :=
      agrees z ⟨⟨.var z, .var z⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), Or.inl rfl⟩
    exact (by decide : y ≠ z) (((hy.trans hz.symm).occurs_iff y).mp rfl)

end TamarinAlgebra.FactoredUnificationTests
