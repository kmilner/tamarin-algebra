import TamarinAlgebra.Core.GroundTerms
import TamarinAlgebra.Spec.Matching

/-! Facts about matching modulo B. The definitions are in
`Spec/Matching.lean`. -/
namespace TamarinAlgebra.Matching
variable {sig : Signature}

theorem matches_of_agrees {p : Problem sig} {σ ρ : Substitution sig}
    (hs : Matches p σ) (ha : Substitution.AgreesOn (Observed p) ρ σ) : Matches p ρ := by
  intro e he
  exact (e.lhs.subst_equiv ρ.image σ.image (fun v hv => ha v ⟨e, he, hv⟩)).trans (hs e he)

end TamarinAlgebra.Matching
