import TamarinRuntime.Whole

namespace Tamarin.Whole
namespace Tree

mutual
  theorem emit_injective (a b : Tree) (xs ys : List UInt64)
      (h : a.emit xs = b.emit ys) : a = b ∧ xs = ys := by
    cases a <;> cases b <;> simp only [emit, List.cons.injEq] at h
    · obtain ⟨hk, hi, hs, ht⟩ := h.2
      exact ⟨by simp [hk, hi, hs], ht⟩
    · simp at h
    · simp at h
    · obtain ⟨hk, hi, ht⟩ := h.2
      obtain ⟨ha, ht⟩ := emitArgs_injective _ _ _ _ ht
      exact ⟨by simp [hk, hi, ha], ht⟩
  theorem emitArgs_injective (as bs : List Tree) (xs ys : List UInt64)
      (h : emitArgs as (2 :: xs) = emitArgs bs (2 :: ys)) : as = bs ∧ xs = ys := by
    cases as with
    | nil =>
      cases bs with
      | nil => exact ⟨rfl, (List.cons.inj h).2⟩
      | cons b bs => cases b <;> simp [emitArgs, emit] at h
    | cons a as =>
      cases bs with
      | nil => cases a <;> simp [emitArgs, emit] at h
      | cons b bs =>
        obtain ⟨hab, hr⟩ := emit_injective a b _ _ h
        obtain ⟨he, ht⟩ := emitArgs_injective as bs _ _ hr
        exact ⟨by simp [hab, he], ht⟩
end

theorem key_injective : Function.Injective key := fun a b h => (emit_injective a b [] [] h).1

instance : LawfulBEq Tree where
  rfl := by intro a; change (a.key == a.key) = true; simp
  eq_of_beq := by intro a b h; change (a.key == b.key) = true at h; exact key_injective (beq_iff_eq.mp h)

end Tree

end Tamarin.Whole
