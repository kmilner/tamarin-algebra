import TamarinAlgebra.Runtime.Wire.Whole

/-! Prefix codes, keys and the canonical child order of the trees TamarinAlgebra.Runtime.Wire.Whole
decodes. `==` on trees compares their keys. -/
namespace TamarinAlgebra.Whole

namespace Tree

/- Prefix codes have disjoint leaf, application and end-of-children tags.
The tail argument avoids repeated concatenation. -/
mutual
  def emit : Tree → List UInt64 → List UInt64
    | .leaf k i s, tail => 0 :: k :: i :: s :: tail
    | .app k i args, tail => 1 :: k :: i :: emitArgs args (2 :: tail)
  def emitArgs : List Tree → List UInt64 → List UInt64
    | [], tail => tail
    | t :: ts, tail => emit t (emitArgs ts tail)
end

def key (t : Tree) := t.emit []

instance : BEq Tree := ⟨fun a b => a.key == b.key⟩

end Tree

def parts (id : UInt64) (t : Tree) : List Tree :=
  match t with
  | .app 4 j xs => if id = j then xs else [t]
  | _ => [t]

def order (xs : List Tree) : List Tree :=
  xs.mergeSort (fun a b => decide (a.key ≤ b.key))

def make (kind id : UInt64) (args : List Tree) : Tree :=
  if kind = 4 then .app kind id (order (args.flatMap (parts id)))
  else if kind = 3 then .app kind id (order args)
  else .app kind id args

mutual
  def canonical : Tree → Tree
    | .leaf k i s => .leaf k i s
    | .app k i args => make k i (canonicalArgs args)
  def canonicalArgs : List Tree → List Tree
    | [] => []
    | t :: ts => canonical t :: canonicalArgs ts
end

end TamarinAlgebra.Whole
