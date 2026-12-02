import Tamarin.XorFlatNormal
import Tamarin.XorMatchingValuations

/-! Decode a partner row using one Fresh name for each pair, retaining the
other inputs. The factor through a row must reproduce its output by ordinary
substitution. In particular, it cannot cancel anything else in that output. -/
namespace Tamarin.Rewriting.FreshXor.Flat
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

end Tamarin.Rewriting.FreshXor.Flat
