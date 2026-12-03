import TamarinAlgebra.Runtime.AC.Feasibility.ACCertificate
import TamarinAlgebra.AC.Feasibility.ACReducedFeasibility
import TamarinAlgebra.AC.Feasibility.ACSeparation

namespace TamarinAlgebra.ACFeasibility
open ACBasis
variable {n : Nat}

/-- The two accepted verdicts have disjoint mathematical meanings. Any
candidate generator can use this interface, including an incomplete search. -/
theorem checkCertificate_sound (rows : List (Row n)) (c : Simplex.Certificate) {b}
    (checked : checkCertificate rows c = some b) : b = true ↔ Feasible rows := by
  cases c with
  | primal x =>
    dsimp only [checkCertificate] at checked
    split at checked <;> try contradiction
    split at checked <;> try contradiction
    rename_i h
    cases checked
    obtain ⟨pos,sol⟩ := (positiveCertificate_iff _ _).mp h
    exact iff_of_true rfl ⟨_,sol,pos⟩
  | dual y =>
    dsimp only [checkCertificate] at checked
    split at checked <;> try contradiction
    rename_i h
    cases checked
    exact iff_of_false (by decide) (Separation.separates_refutes h)

theorem certifiedSearch_sound (rows : List (Row n)) {b} (done : certifiedSearch rows = some b) :
    b = true ↔ Feasible rows := by
  obtain ⟨c,_,ok⟩ := Option.bind_eq_some_iff.mp done
  exact checkCertificate_sound rows c ok

end TamarinAlgebra.ACFeasibility
