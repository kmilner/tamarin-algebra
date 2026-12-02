import Tamarin.WholeOrdering

namespace Tamarin.Whole

/-- Remove a nested application of the same AC symbol, at any depth. The
ordered child lists retain every occurrence. A binary source tree can be
represented by any mixture of binary and flat rows obtained this way. -/
inductive Layout : Tree → Tree → Prop where
  | refl (t) : Layout t t
  | trans {a b d : Tree} : Layout a b → Layout b d → Layout a d
  | child {a b : Tree} (k i) (pre post : List Tree) : Layout a b →
      Layout (.app k i (pre ++ a :: post)) (.app k i (pre ++ b :: post))
  | flatten (i) (pre inner post : List Tree) :
      Layout (.app 4 i (pre ++ .app 4 i inner :: post)) (.app 4 i (pre ++ inner ++ post))

end Tamarin.Whole
