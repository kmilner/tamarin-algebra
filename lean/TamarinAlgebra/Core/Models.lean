import TamarinAlgebra.Core.Algebra
import TamarinAlgebra.Spec.Models

/-!
# Models of B

The definitions are in `Spec/Models.lean`. Countermodels give an independent
way to check the strength of `EquivB`: they can disprove accidental unit,
idempotence or associativity laws. They are not implementations of
normalization or unification.
-/
namespace TamarinAlgebra

/-- AC adds weights. C combines them symmetrically but non-associatively.
Free functions count their root and children. -/
abbrev weightModel (sig : Signature) : Model sig where
  Carrier := Nat
  atom := fun _ => 1
  free := fun _ args => 1 + (List.ofFn args).sum
  comm := fun _ a b => (a + b + 1) * (a + b + 1)
  ac := fun _ a b => a + b
  comm_swap := by intros; simp only [Nat.add_comm]
  ac_swap := by intros; apply Nat.add_comm
  ac_assoc := by intros; apply Nat.add_assoc

end TamarinAlgebra
