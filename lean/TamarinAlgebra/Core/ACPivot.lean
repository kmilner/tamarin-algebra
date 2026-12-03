import TamarinAlgebra.Core.AtomicACPair

/-! The AC factors of a list of terms under one substitution, and the
occurrences of a variable in a conjunction with one more equation. -/
namespace TamarinAlgebra.ACPivot
open Cancellation AtomicACPair
variable {sig : Signature}

/-- Expanded occurrences under one simultaneous substitution. -/
noncomputable def factors (f : sig.ACSym) (σ : Substitution sig) (xs : List (Term sig)) :=
  xs.flatMap fun x => flatten f (σ.apply x)

theorem fold_factors (f : sig.ACSym) (σ : Substitution sig) (u : Term sig) (us : List (Term sig)) :
    flatten f (σ.apply (ACRepresentation.fold f u us)) = factors f σ (u :: us) := by
  induction us generalizing u with
  | nil => simp [ACRepresentation.fold,factors]
  | cons y ys ih =>
    change flatten f (.ac f (σ.apply u) (σ.apply (ACRepresentation.fold f y ys))) = _
    rw [flatten_ac,ih]; rfl

namespace Query

theorem occurs_cons (l r : Term sig) (tail : Problem sig) (v : Variable) :
    Problem.Occurs (⟨l,r⟩ :: tail) v ↔ (l.Occurs v ∨ r.Occurs v) ∨ tail.Occurs v := by
  simp [Problem.Occurs]

end Query
end TamarinAlgebra.ACPivot
