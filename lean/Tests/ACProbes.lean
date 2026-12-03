import TamarinAlgebra.AC.Feasibility.ACRationalProjection
import TamarinAlgebra.AC.Feasibility.ACReducedFeasibility
import TamarinAlgebra.AC.Feasibility.ACColumnSupport
import TamarinAlgebra.Runtime

namespace TamarinAlgebra.GraphUnificationTests
open Executable

private def groupRow (k : Fin 37 → Nat) (l : Fin 37 → Nat) : ACBasis.Row 37 := .ofWeights k l
private def base37 := groupRow (fun i => if i.val < 19 then 1 else 0) (fun i => if 19 ≤ i.val then 1 else 0)
private def ratio37 (a b : Nat) := groupRow (fun i => if 1 ≤ i.val ∧ i.val < 19 then a else 0)
  (fun i => if 19 ≤ i.val then b else 0)
private def pair37 (a b : Nat) := [base37, ratio37 a b]

#guard (ACFeasibility.direct (pair37 2 1)).isNone
#guard (ACFeasibility.reducedFeasible (pair37 2 1)).isNone
#guard (ACFeasibility.reducedFeasible (pair37 1 2)).isNone
#guard ACFeasibility.ColumnSupport.run (pair37 2 1) 4096 == some true
#guard ACFeasibility.ColumnSupport.run (pair37 1 2) 4096 == some false
#guard (ACFeasibility.ColumnSupport.run (pair37 1 2) 32).isNone

-- Two variables with signed coefficients from -2 through 2. Every
-- nonzero mixed row fixes a ratio represented in the 2×2 positive grid.
private def smallRows : List (ACBasis.Row 2) :=
  (List.range 5).flatMap fun a => (List.range 5).map fun b =>
    ACBasis.Row.ofWeights (fun i => if i.val = 0 then a else b) (fun _ => 2)
private def reducedStress := smallRows.all fun a => smallRows.all fun b =>
  let witnesses := [#[1,1],#[1,2],#[2,1],#[2,2]]
  let positive := witnesses.any fun x =>
    [a,b].all fun r => ACBasis.dot r.pos (fun i => x[i.val]!) == ACBasis.dot r.neg (fun i => x[i.val]!)
  ACFeasibility.reducedFeasible [a,b] == some positive
#guard reducedStress

private def expensive : ACBasis.Row 3 := .ofWeights (fun i => #[131,1,0][i.val]!) (fun i => #[0,0,137][i.val]!)
-- The new mandatory domain is certified independently of the execution.
example : ACBasis.RationalProjection.Within [expensive, expensive] := by
  simp only [ACBasis.RationalProjection.Within,ACBasis.RationalProjection.sizes]
  decide
#guard (Homogeneous.boundedBasis [expensive]).isNone
#guard (ACBasis.RationalProjection.basis [expensive]).isSome
-- 16 positive and 16 negative columns produce all 256 mixed pairs. A
-- second cross product exceeds the limit and defers before allocation.
private def partition (q : Fin 32 → Bool) : ACBasis.Row 32 :=
  .ofWeights (fun i => if q i then 1 else 0) (fun i => if q i then 0 else 1)
private def halves := partition (fun i => i.val < 16)
private def parity := partition (fun i => i.val % 2 == 0)
#guard ((ACBasis.RationalProjection.basis [halves]).map List.length) == some 256
#guard (ACBasis.RationalProjection.basis [parity,halves]).isNone
-- A coordinate beyond the bit budget cannot enter another stage.
#guard (ACBasis.RationalProjection.basis [ACBasis.Row.ofWeights
  (fun i : Fin 2 => if i.val = 0 then 2^128 else 0) (fun i => i.val)]).isNone

end TamarinAlgebra.GraphUnificationTests
