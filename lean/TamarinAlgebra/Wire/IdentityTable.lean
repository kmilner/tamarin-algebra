import TamarinAlgebra.Wire.TermEncoding

/-! Identity tables preserve values, not just hashes, printed names, or numeric
variable indices. This is the mathematical model of the Rust request-local
bidirectional interner; validation of the Rust implementation remains separate.
-/
namespace TamarinAlgebra

structure IdentityTable (α : Type) where
  entries : List α
  unique : entries.Nodup

namespace IdentityTable
variable {α : Type} [DecidableEq α]

def encode (t : IdentityTable α) (a : α) : Option Nat :=
  if a ∈ t.entries then some (t.entries.idxOf a) else none

def decode (t : IdentityTable α) (id : Nat) : Option α := t.entries[id]?

theorem decode_encode (t : IdentityTable α) (a : α) (h : a ∈ t.entries) :
    t.decode (t.entries.idxOf a) = some a := by
  simp only [decode, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-- The executable reference transition mirrors request-local Rust interning:
existing IDs are retained; new values append one row, without truncation. -/
def intern (t : IdentityTable α) (a : α) : IdentityTable α × Nat :=
  if h : a ∈ t.entries then (t, t.entries.idxOf a)
  else (⟨t.entries ++ [a], by
    simp [List.nodup_append, t.unique]
    intro b hb he; subst b; exact h hb⟩, t.entries.length)

theorem intern_decode (t : IdentityTable α) (a : α) :
    (t.intern a).1.decode (t.intern a).2 = some a := by
  unfold intern
  split
  · exact t.decode_encode a ‹_›
  · simp [decode]

theorem intern_preserves (t : IdentityTable α) (a : α) (id : Nat)
    (h : id < t.entries.length) : (t.intern a).1.decode id = t.decode id := by
  unfold intern
  split
  · rfl
  · simp [decode, List.getElem?_append, h]

/-- Concrete variable identity includes the name and sort as well as the
index. Names are bytes here, matching Rust string/byte equality exactly. -/
structure VariableKey where
  name : List UInt8
  sort : SortId
  index : UInt64
  deriving DecidableEq, Repr

end IdentityTable
end TamarinAlgebra
