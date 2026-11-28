import Tamarin.MaudeVariantsNarrowStep

/-!
# The unifier of the variant's problem from a canonical answer

`lift` numbers the variables of a canonical answer and the variables of the
variant outside the subterm apart (`lift.merge`), and gives the images of the
equation's variables and of the variant's. Under a valuation of the answer's
variables and of the variant's term variables outside the subterm, there is a
valuation of the lifted numbering that gives the lifted images the same
values (`lift_spec`).
-/
namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-! ### Numbering apart -/

theorem merge_spec (A B : Array Nat) :
    ∀ (f i j : Nat) (ca oa : Array Nat), i ≤ A.size → j ≤ B.size → ca.size = i → oa.size = j →
      (ca.toList ++ oa.toList).Nodup → (∀ x ∈ ca.toList ++ oa.toList, x < i + j) →
      A.size + B.size + 1 ≤ f + i + j →
      (lift.merge A B f i j (i + j) ca oa).1.size = A.size ∧ (lift.merge A B f i j (i + j) ca oa).2.size = B.size ∧
      ((lift.merge A B f i j (i + j) ca oa).1.toList ++ (lift.merge A B f i j (i + j) ca oa).2.toList).Nodup ∧
      ∀ x ∈ (lift.merge A B f i j (i + j) ca oa).1.toList ++ (lift.merge A B f i j (i + j) ca oa).2.toList,
        x < A.size + B.size
  | 0, i, j, ca, oa, hi, hj, _, _, _, _, hf => by omega
  | f + 1, i, j, ca, oa, hi, hj, hca, hoa, nd, lt, hf => by
    have pushA : i < A.size → ((ca.push (i + j)).toList ++ oa.toList).Nodup ∧
        ∀ x ∈ (ca.push (i + j)).toList ++ oa.toList, x < (i + 1) + j := by
      intro _
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Array.toList_push, List.append_assoc, List.singleton_append]
        exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (lt _ h), nd⟩)
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · have := lt x (List.mem_append_left _ hx); omega
        · omega
        · have := lt x (List.mem_append_right _ hx); omega
    have pushB : j < B.size → (ca.toList ++ (oa.push (i + j)).toList).Nodup ∧
        ∀ x ∈ ca.toList ++ (oa.push (i + j)).toList, x < i + (j + 1) := by
      intro _
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [Array.toList_push, ← List.append_assoc]
        rw [List.nodup_append]
        refine ⟨nd, by simp, fun a ha b hb hab => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact Nat.lt_irrefl _ (lt _ ha)
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx | rfl
        · have := lt x (List.mem_append_left _ hx); omega
        · have := lt x (List.mem_append_right _ hx); omega
        · omega
    unfold lift.merge
    split
    · next c o hc ho =>
      have hiA : i < A.size := (Array.getElem?_eq_some_iff.mp hc).1
      have hjB : j < B.size := (Array.getElem?_eq_some_iff.mp ho).1
      split
      · have := merge_spec A B f (i + 1) j (ca.push (i + j)) oa hiA hj (by simp [hca]) hoa (pushA hiA).1
          (pushA hiA).2 (by omega)
        rwa [show i + 1 + j = i + j + 1 by omega] at this
      · have := merge_spec A B f i (j + 1) ca (oa.push (i + j)) hi hjB hca (by simp [hoa]) (pushB hjB).1
          (pushB hjB).2 (by omega)
        rwa [show i + (j + 1) = i + j + 1 by omega] at this
    · next c hc ho =>
      have hiA : i < A.size := (Array.getElem?_eq_some_iff.mp hc).1
      have := merge_spec A B f (i + 1) j (ca.push (i + j)) oa hiA hj (by simp [hca]) hoa (pushA hiA).1
        (pushA hiA).2 (by omega)
      rwa [show i + 1 + j = i + j + 1 by omega] at this
    · next o hc ho =>
      have hjB : j < B.size := (Array.getElem?_eq_some_iff.mp ho).1
      have := merge_spec A B f i (j + 1) ca (oa.push (i + j)) hi hjB hca (by simp [hoa]) (pushB hjB).1
        (pushB hjB).2 (by omega)
      rwa [show i + (j + 1) = i + j + 1 by omega] at this
    · next hc ho =>
      have hiA : A.size ≤ i := by
        rw [Array.getElem?_eq_none_iff] at hc; exact hc
      have hjB : B.size ≤ j := by
        rw [Array.getElem?_eq_none_iff] at ho; exact ho
      dsimp only
      refine ⟨by omega, by omega, nd, fun x hx => ?_⟩
      have := lt x hx; omega

theorem merge_ok (A B : Array Nat) :
    (lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).1.size = A.size ∧
    (lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).2.size = B.size ∧
    ((lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).1.toList ++
      (lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).2.toList).Nodup ∧
    ∀ x ∈ (lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).1.toList ++
      (lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[]).2.toList, x < A.size + B.size :=
  merge_spec A B _ 0 0 #[] #[] (Nat.zero_le _) (Nat.zero_le _) rfl rfl (by simp) (by simp) (by omega)

end Tamarin.MaudeVariants
