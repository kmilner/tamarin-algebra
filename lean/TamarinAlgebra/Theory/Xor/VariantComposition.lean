import TamarinAlgebra.Variants.Join.VariantJoinPacked
import TamarinAlgebra.Theory.Xor.BinaryXorNormal

/-! Normal representatives of the opaque factors of an XOR sum: every Msg term
of the binary XOR table has a normal form whose opaque factors are normal. -/

namespace TamarinAlgebra.Rewriting.BinaryXor
open Cancellation
variable {s : Signature} (T : Table s)
noncomputable section
open Classical

/-- All opaque factors of a stable leaf have normal representatives, even
when the leaf instantiates to a sum. This invariant composes at any width. -/
def NormalFactors (t : Term s) := ∀ k ∈ T.bag t, Fact T k

theorem normalFactors_ac {a b : Term s} (l : NormalFactors T a) (r : NormalFactors T b) :
    NormalFactors T (.ac T.f a b) := by
  intro k hk
  rw [FreshXor.Flat.Table.bag,flatten_ac] at hk
  exact (List.mem_append.mp hk).elim (l k) (r k)

private theorem distinct {α : Type} [DecidableEq α] (as : List α) : as.eraseDups.Nodup := by
  cases as with
  | nil => simp
  | cons x as =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],distinct _⟩
termination_by as.length
decreasing_by have := List.length_filter_le (fun (v : α) => !v == x) as; simp; omega

theorem normal_exists {t : Term s} (typed : HasSort t .msg) (root : t.rootSort = .msg)
    (facts : NormalFactors T t) : ∃ u, NormalForm T.R t u := by
  let xs := T.bag t
  let keep := xs.eraseDups.filter fun k => decide (k ≠ T.zeroClass ∧ xs.count k % 2 = 1)
  have nd : keep.Nodup := (distinct xs).filter _
  have mem k : k ∈ keep ↔ k ≠ T.zeroClass ∧ xs.count k % 2 = 1 := by
    simp only [keep,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨List.count_pos_iff.mp ?_,h⟩⟩
    omega
  refine ⟨_,(parity_normalForm T typed root facts nd (fun h => ((mem _).mp h).1 rfl) (ys := keep) ?_ _).mpr (.refl _)⟩
  intro k ne
  by_cases h : k ∈ keep
  · rw [nd.count_of_mem h]; exact (mem k |>.mp h).2
  · rw [List.count_eq_zero.mpr h]
    have odd : xs.count k % 2 ≠ 1 := fun o => h ((mem k).mpr ⟨ne,o⟩)
    change xs.count k % 2 = 0 % 2
    omega

end
end TamarinAlgebra.Rewriting.BinaryXor
