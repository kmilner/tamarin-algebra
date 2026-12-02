import Tamarin.WholeProblem
import Tamarin.WholeLayout
import Tamarin.RootNormalForms
import Tamarin.VariablePermutation
import Tamarin.SortCheck

namespace Tamarin.WholeProblem
open Whole
variable {sig : Signature}

def encodeRows (c : Codec sig) (p : Problem sig) :=
  p.map fun e => (encode c e.lhs, encode c e.rhs)

def Faithful (c : Codec sig) (p : Problem sig) : Prop :=
  ∀ e ∈ p, Live c e.lhs ∧ Live c e.rhs

/-- Each wire root denotes its original term, with any same-symbol AC
children spliced into their parent. Equation order and shared IDs are fixed. -/
inductive RowLayout : List (Tree × Tree) → List (Tree × Tree) → Prop where
  | nil : RowLayout [] []
  | cons {a b x y : Tree} {es rs : List (Tree × Tree)} : Layout a x → Layout b y → RowLayout es rs →
      RowLayout ((a, b) :: es) ((x, y) :: rs)

/-- Every graph accepted by the original binary interface has this layout. -/
theorem RowLayout.refl (rows : List (Tree × Tree)) : RowLayout rows rows := by
  induction rows with
  | nil => exact .nil
  | cons p _ ih => exact .cons (.refl p.1) (.refl p.2) ih

end Tamarin.WholeProblem
