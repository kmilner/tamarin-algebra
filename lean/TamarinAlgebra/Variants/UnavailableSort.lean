import TamarinAlgebra.Unify.Mixed.MixedUnification
import TamarinAlgebra.Spec.Wire.UnifierNames

/-! A Tamarin module can omit TamNat entirely. A sorted instance cannot
remove the occurrence of that sort from a witness by substituting for it. -/
namespace TamarinAlgebra.UnavailableSort
variable {s : Signature}

/-- For any Nat-free caller solution the filtered family has exactly the same
instance test. Dropping an arm with a Nat witness cannot hide a solution. -/
theorem filterNat_iff (p : Problem s) {rows : List (Substitution s)} (hc : CompleteSet p rows)
    (ρ : Substitution s) (clean : ∀ v, p.Occurs v → marked .nat (ρ.image v) = false) :
    p.Solves ρ ↔ ∃ σ ∈ rows.filter (noNatWitness p), Substitution.InstanceOn p.Occurs ρ σ := by
  rw [hc.solves_iff]
  constructor
  · rintro ⟨σ,hs,δ,agree⟩
    refine ⟨σ,List.mem_filter.mpr ⟨hs,?_⟩,δ,agree⟩
    exact clean_images p.variables ρ σ δ (fun v hv => clean v ((p.mem_variables _).mp hv))
      (fun v hv => agree v ((p.mem_variables _).mp hv))
  · rintro ⟨σ,hm,agree⟩
    exact ⟨σ,(List.mem_filter.mp hm).1,agree⟩

end TamarinAlgebra.UnavailableSort
