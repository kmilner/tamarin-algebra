import TamarinAlgebra.Spec.Models
import TamarinAlgebra.Spec.Rewriting

/-!
# Constructor tables with subterm or constant results

The class of tables that the certifier must accept (`theoryCertify_subterm`),
stated on the rules alone. `SubtermTable.Presentation rs`:

* every left side is a free application whose arguments contain no operator
  that heads a left side (`ConstructorRows.Inert`, with
  `ConstructorVariants.operators`, `head` and `ruleHeads`);
* the rules of one head either all return the subterm at one common position
  below the root (`DestructorTable.atPath`), or all return one closed term
  that contains no head of a left side and has fewer symbols than the left
  side (`symbols`);
* every result has the sort of the root of its left side.

This is the shape of the equations of pairing, encryption, signatures and of
user equations of the same kind. Nothing here says how such a table is
recognized.
-/

namespace TamarinAlgebra.DestructorTable
open Rewriting
variable {s : Signature}

def atPath (t : Term s) : List Nat → Option (Term s)
  | [] => some t
  | i :: p => match t with
    | .free f xs => if h : i < s.arity f then atPath (xs ⟨i,h⟩) p else none
    | _ => none

end TamarinAlgebra.DestructorTable

namespace TamarinAlgebra.Rewriting
variable {sig : Signature} {R : Root sig}

namespace ConstructorVariants

def head (t : Term sig) := (headModel sig).eval Head.var t

variable {safe : Head sig → Prop}

def operators : Term sig → List (Head sig)
  | .var _ | .atom _ => []
  | .free f xs => .free f :: (List.ofFn fun i => operators (xs i)).flatten
  | .ac f a b => .ac f :: operators a ++ operators b
  | .comm f a b => .comm f :: operators a ++ operators b

def ruleHeads (rules : List (Equation sig)) := rules.map (fun r => head r.lhs)

end ConstructorVariants

end TamarinAlgebra.Rewriting

namespace TamarinAlgebra.ConstructorRows
open Rewriting ConstructorVariants DestructorTable
variable {s : Signature} {rs : Problem s} {r : Equation s}

/-- An argument pattern can inspect any free, C or AC constructors absent
from the heads of the whole table. Repeated pattern variables are allowed. -/
def Inert (rs : Problem s) (t : Term s) := ∀ f ∈ operators t, f ∉ ruleHeads rs

end TamarinAlgebra.ConstructorRows

namespace TamarinAlgebra.SubtermTable
open Rewriting ConstructorVariants
variable {s : Signature}

/-- The number of positions of a term that hold an operator or a name. -/
def symbols : Term s → Nat
  | .var _ => 0
  | .atom _ => 1
  | .free _ xs => 1 + (List.ofFn fun i => symbols (xs i)).sum
  | .comm _ a b => 1 + symbols a + symbols b
  | .ac _ a b => 1 + symbols a + symbols b

structure Presentation (rs : Problem s) : Prop where
  patterns : ∀ r ∈ rs, ∃ f xs, r.lhs = .free f xs ∧ ∀ i, ConstructorRows.Inert rs (xs i)
  results : ∀ r ∈ rs,
    (∃ p : List Nat, p ≠ [] ∧ ∀ q ∈ rs, head q.lhs = head r.lhs →
      DestructorTable.atPath q.lhs p = some q.rhs) ∨
    (r.rhs.Ground ∧ ConstructorRows.Inert rs r.rhs ∧ symbols r.rhs < symbols r.lhs ∧
      ∀ q ∈ rs, head q.lhs = head r.lhs → q.rhs = r.rhs)
  typed : ∀ r ∈ rs, HasSort r.rhs r.lhs.rootSort

end TamarinAlgebra.SubtermTable
