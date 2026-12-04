import TamarinAlgebra.Theory.Xor.XorFlatNormal
import TamarinAlgebra.Theory.Xor.XorMatchingValuations

/-! A substitution commutes with the sum a flat XOR table builds from a list of
terms. -/
namespace TamarinAlgebra.Rewriting.FreshXor.Flat
variable {sig : Signature} {n : Nat}
open XorMatchings

private theorem subst_fold (σ : Substitution sig) (f : sig.ACSym) (a : Term sig) (xs : List (Term sig)) :
    σ.apply (ACRepresentation.fold f a xs) = ACRepresentation.fold f (σ.apply a) (xs.map σ.apply) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (Term.ac f (σ.apply a)) (ih b)

theorem Table.subst_value (T : Table sig) (σ : Substitution sig) (xs : List (Term sig)) :
    σ.apply (T.value xs) = T.value (xs.map σ.apply) := by
  cases xs with
  | nil => exact T.toTable.fixes_zero σ
  | cons a as => exact subst_fold σ _ a as

end TamarinAlgebra.Rewriting.FreshXor.Flat
