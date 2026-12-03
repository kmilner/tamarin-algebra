import TamarinAlgebra.Theory.DH.DHTowerReduction

/-! Both operands of a well-sorted DH power are messages. -/
namespace TamarinAlgebra.Rewriting.DHTower
open DHPeer ConstructorVariants Cancellation
variable {sig : Signature} {s : Symbols sig} {T : Table s} {E : ExtraTable T}

theorem pow_types {a x : Term sig} (ty : HasSort (s.power a x) .msg) : HasSort a .msg ∧ HasSort x .msg := by
  have h := Term.checkSort_complete ty
  simp only [Symbols.power,Term.checkSort,Bool.and_eq_true,List.all_eq_true] at h
  have each (i : Fin (sig.arity s.pow)) := Term.checkSort_sound _ _ (h.2 i (List.mem_finRange i))
  exact ⟨by simpa [s.powInput] using each ⟨0,by rw [s.powArity]; decide⟩,
    by simpa [s.powInput] using each ⟨1,by rw [s.powArity]; decide⟩⟩

end TamarinAlgebra.Rewriting.DHTower
