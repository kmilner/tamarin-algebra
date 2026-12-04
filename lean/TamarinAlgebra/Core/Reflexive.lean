import TamarinAlgebra.Core.Unification

/-! Reflexive equations impose no constraints, even for nonground inputs.
This specifies mathematical answer coverage, not Maude's redundant enumeration. -/
namespace TamarinAlgebra.Reflexive

def Recognized {sig : Signature} (p : Problem sig) : Prop :=
  ∀ e ∈ p, e.lhs = e.rhs

theorem identity_complete {sig : Signature} (p : Problem sig) (hp : Recognized p) :
    CompleteSet p [Substitution.identity] := by
  constructor
  · intro σ hσ e he
    rw [hp e he]; exact .refl _
  · intro ρ _
    refine ⟨Substitution.identity, by simp, ρ, ?_⟩
    intro v _; exact .refl _

end TamarinAlgebra.Reflexive
