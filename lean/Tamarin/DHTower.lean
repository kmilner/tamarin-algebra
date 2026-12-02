import Tamarin.DHProductUnique

/-! A positive exponent product may cancel any submultiset of negative factors in
a received power. The mask ranges over occurrences, so two exponent positions
may be equal after substitution without losing multiplicity. -/
namespace Tamarin.Rewriting.DHTower
open DHPeer Cancellation
variable {α β : Type} {sig : Signature}

noncomputable section
open Classical

def packed (s : Symbols sig) (ts : List (Term sig)) := ACRepresentation.decode s.mul ts

private theorem bag_packed (s : Symbols sig) (ts : List (Term sig)) :
    Balance.bag s (packed s ts) = ts.flatMap (Cancellation.flatten s.mul) := by
  cases ts with
  | nil => rfl
  | cons x xs =>
    change Cancellation.flatten s.mul (ACRepresentation.fold s.mul x xs) = _
    induction xs generalizing x with
    | nil => simp [ACRepresentation.fold]
    | cons y ys ih => simp [ACRepresentation.fold,Cancellation.flatten_ac,ih]

theorem bag_factors (s : Symbols sig) (ts : List (Term sig)) (positive : ∀ t ∈ ts, Factor s t) :
    Balance.bag s (packed s ts) = ts.map classOf := by
  rw [bag_packed]
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.flatMap_cons,(positive t List.mem_cons_self).single,
      ih (fun a h => positive a (List.mem_cons_of_mem _ h))]

end
end Tamarin.Rewriting.DHTower
