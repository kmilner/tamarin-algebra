import Tamarin.Unification

/-! Reflexive equations impose no constraints, even for nonground inputs.
This specifies mathematical answer coverage, not Maude's redundant enumeration. -/
namespace Tamarin.Reflexive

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

theorem identity_correctIn {sig : Signature} (p : Problem sig) (hp : Recognized p)
    (avoid : List Variable) : Outcome.CorrectIn p avoid (.complete [Substitution.identity]) := by
  constructor
  · exact identity_complete p hp
  · intro σ hσ
    have := List.mem_singleton.mp hσ; subst σ
    intro v _; rfl
  · intro σ hσ
    have := List.mem_singleton.mp hσ; subst σ
    intro v hv w hw hn
    exact False.elim (hn (hw ▸ hv))

end Tamarin.Reflexive
