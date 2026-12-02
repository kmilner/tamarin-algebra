import Tamarin.DHTowerReduction

/-! Term-level converse to replay of a positive DH tower exponent. A row
captures both the input image and its normalized output with the same witnesses. -/
namespace Tamarin.Rewriting.DHTower
open DHPeer ConstructorVariants Cancellation
variable {sig : Signature} {s : Symbols sig} {T : Table s} {E : ExtraTable T}

theorem pow_types {a x : Term sig} (ty : HasSort (s.power a x) .msg) : HasSort a .msg ∧ HasSort x .msg := by
  have h := Term.checkSort_complete ty
  simp only [Symbols.power,Term.checkSort,Bool.and_eq_true,List.all_eq_true] at h
  have each (i : Fin (sig.arity s.pow)) := Term.checkSort_sound _ _ (h.2 i (List.mem_finRange i))
  exact ⟨by simpa [s.powInput] using each ⟨0,by rw [s.powArity]; decide⟩,
    by simpa [s.powInput] using each ⟨1,by rw [s.powArity]; decide⟩⟩

end Tamarin.Rewriting.DHTower
