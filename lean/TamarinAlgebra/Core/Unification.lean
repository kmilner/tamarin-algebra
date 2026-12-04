import TamarinAlgebra.Core.Substitution
import TamarinAlgebra.Spec.Unification

/-!
# Facts about unification answers

The definitions (`CompleteSet`, `DomainRestricted`, `FreshFor`, …) are in
`Spec/Unification.lean`. Here: solutions are closed under instances, so for a
complete set coverage is an equivalence (`CompleteSet.solves_iff`), and the
refinements of `AnswerSetEquivalent` and `OutputRefinement` preserve
correctness.
-/
namespace TamarinAlgebra

namespace Problem
variable {sig : Signature}

theorem solves_compose (p : Problem sig) {σ : Substitution sig}
    (h : p.Solves σ) (δ : Substitution sig) : p.Solves (δ.compose σ) := by
  intro e he
  rw [Substitution.apply_compose, Substitution.apply_compose]
  exact (h e he).subst δ.image

/-- Coverage on input variables is strong enough to preserve solutions. -/
theorem solves_instance (p : Problem sig) {ρ σ : Substitution sig}
    (h : p.Solves σ) (instanceOf : Substitution.InstanceOn p.Occurs ρ σ) :
    p.Solves ρ := by
  obtain ⟨δ, hδ⟩ := instanceOf
  intro e he
  have hl := e.lhs.subst_equiv ρ.image (δ.compose σ).image
    (fun v hv => hδ v ⟨e, he, Or.inl hv⟩)
  have hr := e.rhs.subst_equiv ρ.image (δ.compose σ).image
    (fun v hv => hδ v ⟨e, he, Or.inr hv⟩)
  exact .trans hl (.trans (p.solves_compose h δ e he) hr.symm)

end Problem

/-- For any solution ρ, coverage by a complete set is an iff, not just a
one-way promise. This is the denotation an optimization must preserve. -/
theorem CompleteSet.solves_iff {sig : Signature} {p : Problem sig}
    {answers : List (Substitution sig)} (h : CompleteSet p answers)
    (ρ : Substitution sig) :
    p.Solves ρ ↔ ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ := by
  constructor
  · exact h.covers ρ
  · intro ⟨σ, hσ, hi⟩
    exact p.solves_instance (h.sound σ hσ) hi

theorem AnswerSetEquivalent.preserves_complete {sig : Signature} {p : Problem sig}
    {semantic represented : List (Substitution sig)}
    (equivalent : AnswerSetEquivalent p semantic represented)
    (complete : CompleteSet p semantic) : CompleteSet p represented := by
  constructor
  · intro σ hσ
    apply (complete.solves_iff σ).mpr
    exact (equivalent σ).mpr ⟨σ, hσ, Substitution.instanceOn_refl p.Occurs σ⟩
  · intro ρ hρ
    exact (equivalent ρ).mp (complete.covers ρ hρ)

theorem OutputRefinement.preserves_correct {sig : Signature} {request : Request sig}
    {semantic represented : List (Substitution sig)}
    (refinement : OutputRefinement request semantic represented)
    (complete : CompleteSet request.problem semantic) :
    (Outcome.complete represented).CorrectIn request.problem request.avoid :=
  ⟨refinement.equivalent.preserves_complete complete, refinement.domain, refinement.fresh⟩

end TamarinAlgebra
