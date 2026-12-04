import TamarinAlgebra.AC.Feasibility.ACRowReduction
import TamarinAlgebra.AC.Feasibility.ACDirectFeasibility

/-! Fixed arithmetic reference for mandatory completion of the reversible
row reducer. It uses signed coefficients, a least-index pivot, and exact
primitive normalization. Intermediate coefficient limits apply to rows that
are updated. No verdict or success flag from a candidate defines this domain. -/
namespace TamarinAlgebra.ACBasis.RowReduction
variable {n : Nat}

namespace Reference

def signed (r : Row n) (i : Fin n) : Int := (r.pos i : Int) - r.neg i

def pivot (r : Row n) : Option (Fin n) :=
  ((List.finRange n).filter (fun i => signed r i != 0)).head?

private def magnitude (r : Row n) (j : Fin n) := r.pos j + r.neg j

private def directed (r : Row n) (j i : Fin n) : Int :=
  if signed r j < 0 then -signed r i else signed r i

private def primitive (v : Fin n → Int) : Row n :=
  let p := fun i => (v i).toNat
  let q := fun i => (-(v i)).toNat
  let gcd := max 1 ((List.ofFn p ++ List.ofFn q).foldr Nat.gcd 0)
  { pos := fun i => p i / gcd, neg := fun i => q i / gcd
    disjoint := fun i => by
      by_cases h : v i ≤ 0
      · exact .inl (by simp [p,Int.toNat_eq_zero.mpr h])
      · exact .inr (by simp [q,Int.toNat_eq_zero.mpr (by omega : -(v i) ≤ 0)]) }

/-- Cross multiply row coefficients over the integers, with both selected
pivot entries oriented positively. An untouched row retains its previous scale. -/
def step (p t : Row n) (j : Fin n) : Row n :=
  if signed t j = 0 then t else
    primitive fun i => (magnitude p j : Int) * directed t j i - (magnitude t j : Int) * directed p j i

def output : Nat → List (Row n) → List (Row n)
  | 0, rs => rs
  | _+1, [] => []
  | k+1, p::ts => p :: output k (match pivot p with | none => ts | some j => ts.map (step p · j))

def coefficientsFit : Nat → List (Row n) → Prop
  | 0, _ | _+1, [] => True
  | k+1, p::ts => match pivot p with
    | none => coefficientsFit k ts
    | some j =>
      (∀ t ∈ ts, signed t j ≠ 0 → ∀ i, (step p t j).pos i < 2^128 ∧ (step p t j).neg i < 2^128) ∧
      coefficientsFit k (ts.map (step p · j))

end Reference

def Within (rs : List (Row n)) : Prop :=
  n*rs.length*rs.length ≤ 524288 ∧ Reference.coefficientsFit rs.length rs ∧
    ACFeasibility.DirectWithin (Reference.output rs.length rs)

end TamarinAlgebra.ACBasis.RowReduction
