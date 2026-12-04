import TamarinAlgebra.Spec.Wire.Packets

/-!
# Which variables a matching request lets bind

`TotalMatchWire.Bindable ids v`: the matching exports receive the identifiers
of the pattern variables that may be bound; every other variable keeps itself
(`Matching.Scoped`, `Spec/Matching.lean`).
-/

namespace TamarinAlgebra.TotalMatchWire
open TotalUnifyWire Packet
variable {d : Dictionary}

/-- The spec reads a caller's list of bindable numeric IDs directly. Only
pattern occurrences can be assigned, independently of the implementation's
choice of worklist. -/
def Bindable (ids : Array UInt64) (v : Variable) : Prop := ∃ i ∈ ids, i.toNat = v.id

end TamarinAlgebra.TotalMatchWire
