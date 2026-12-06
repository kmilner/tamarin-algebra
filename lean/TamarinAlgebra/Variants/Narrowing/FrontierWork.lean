import TamarinAlgebra.Core.ACRepresentation
import TamarinAlgebra.Core.VariablePermutation

/-! The work the certifier charges before it narrows or unifies: estimates of
root/rule comparisons, where an AC position may select any nonempty
subproduct. They only spend the work counter (`Work`); passing them never
certifies an answer. -/
namespace TamarinAlgebra.FrontierWork
variable {s : Signature} [DecidableEq s.ACSym]

/-- Under an AC head, shared variable classes can branch even when that head
is nested inside a free or commutative rule pattern. -/
private def acVariables : Term s → List Variable
  | .var _ | .atom _ => []
  | .free _ xs => (List.ofFn fun i => acVariables (xs i)).flatten
  | .comm _ a b => acVariables a ++ acVariables b
  | .ac _ a b => a.variables ++ b.variables

private def positions : Term s → Nat
  | .var _ | .atom _ => 1
  | .free _ xs => 1 + (List.ofFn fun i => positions (xs i)).sum
  | .comm _ a b => 2 + positions a + positions b
  | .ac f a b => 2 ^ min 20 ((ACRepresentation.flatten f a).length + (ACRepresentation.flatten f b).length) +
      positions a + positions b

/-- The work charged for narrowing the terms `q` with the rules: their
positions, an AC product of `k` operands counting `2 ^ k`, times the positions
of the rules, a rule counting once for each way its AC captures can branch. -/
def cost (rules : Problem s) (q : List (Term s)) : Nat :=
  let table := (rules.map fun r =>
    (positions r.lhs + positions r.rhs) * 2 ^ min 20 (acVariables r.lhs).eraseDups.length).sum
  (1 + table) * (q.map positions).sum

/-- The work charged for unifying two rule patterns. They are standardized
apart, so even identical source variable IDs on the two sides count
separately. -/
def rootPairCost (p q : Term s) : Nat :=
  let captures := (acVariables p).eraseDups.length + (acVariables q).eraseDups.length
  (positions p + 1) * (positions q + 1) * 2 ^ min 20 captures

end TamarinAlgebra.FrontierWork
