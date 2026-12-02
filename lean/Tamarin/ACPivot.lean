import Tamarin.AtomicACPair

/-! Select one indivisible occurrence in a sorted AC equation. Its owner on
the opposite side either equals it or contains a nonempty, sorted remainder.
The one-open-operand specialization emits a finite set of ordinary equation
systems and keeps the entire caller problem in every continuation. -/
namespace Tamarin.ACPivot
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
end Tamarin.ACPivot
