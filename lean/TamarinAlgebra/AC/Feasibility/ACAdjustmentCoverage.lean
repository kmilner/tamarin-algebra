import TamarinAlgebra.AC.Feasibility.ACRowReductionCoverage
import TamarinAlgebra.AC.Feasibility.ACReducedFeasibility

/-! A structural positive-feasibility floor for back substitution. Each pivot
is alone on its side, the opposite side is nonempty, and later equations
omit that pivot. Clearing a denominator may scale all coordinates. A fixed
product of row bounds controls the entire construction before it runs. -/
namespace TamarinAlgebra.ACFeasibility.Adjustment
open ACBasis
variable {n : Nat}

private def first (r : Row n) :=
  (List.finRange n).find? (fun i => 0 < r.pos i || 0 < r.neg i)

def side (r : Row n) (j : Fin n) : Vec n := if r.neg j = 0 then r.pos else r.neg
def opposite (r : Row n) (j : Fin n) : Vec n := if r.neg j = 0 then r.neg else r.pos

/-- A zero row imposes no condition. For a nonzero row the least nonzero
column is reserved for solving this equation without changing any later
equation except by a common positive multiple. -/
def Triangular : List (Row n) → Prop
  | [] => True
  | r :: rs => Triangular rs ∧ match first r with
    | none => True
    | some j =>
      side r j = spike j (r.pos j + r.neg j) ∧ (∃ i, 0 < opposite r j i) ∧
      ∀ t ∈ rs, t.pos j = 0 ∧ t.neg j = 0

def growth (r : Row n) := max 1 (total r.pos + total r.neg)

def Within (rs : List (Row n)) : Prop :=
  let out := RowReduction.Reference.output rs.length rs
  n*rs.length*rs.length ≤ 524288 ∧ RowReduction.Reference.coefficientsFit rs.length rs ∧
    Triangular out ∧ (out.map growth).prod < 2^128

end TamarinAlgebra.ACFeasibility.Adjustment
