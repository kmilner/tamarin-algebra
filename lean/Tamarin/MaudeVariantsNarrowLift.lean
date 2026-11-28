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


/-! ### The images of the variant's variables -/

/-- The images that the fold of `lift` pushes. -/
def tfold (P : Nat → Bool) (X : Nat → D y) (Y : Nat → D y) : List Nat → Nat → List (D y)
  | [], _ => []
  | k :: ks, q => if P k then X k :: tfold P X Y ks q else Y q :: tfold P X Y ks (q + 1)

theorem foldl_tfold (P : Nat → Bool) (X : Nat → D y) (Y : Nat → D y) :
    ∀ (l : List Nat) (acc : Array (D y)) (q : Nat),
      (l.foldl (fun (x : Array (D y) × Nat) k => if P k = true then (x.1.push (X k), x.2)
        else (x.1.push (Y x.2), x.2 + 1)) (acc, q)).1.toList = acc.toList ++ tfold P X Y l q
  | [], acc, q => by simp [tfold]
  | k :: ks, acc, q => by
    simp only [List.foldl_cons, tfold]
    split
    · next h => rw [foldl_tfold P X Y ks]; simp
    · next h => rw [foldl_tfold P X Y ks]; simp

theorem tfold_get (P : Nat → Bool) (X : Nat → D y) (Y : Nat → D y) :
    ∀ (l : List Nat) (q p : Nat) (hp : p < l.length),
      (tfold P X Y l q)[p]? = some (if P l[p] then X l[p]
        else Y (q + ((l.take p).filter fun k => !P k).length))
  | [], _, _, hp => absurd hp (by simp)
  | k :: ks, q, 0, _ => by
    simp only [tfold]
    split <;> simp_all
  | k :: ks, q, p + 1, hp => by
    simp only [tfold]
    have ih := tfold_get P X Y ks
    split
    · next h =>
      rw [List.getElem?_cons_succ, ih q p (by simpa using hp)]
      simp [h]
    · next h =>
      rw [List.getElem?_cons_succ, ih (q + 1) p (by simpa using hp)]
      have hk : P k = false := by simpa using h
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.filter_cons, hk, Bool.not_false,
        ite_true, List.length_cons]
      rw [show q + 1 + ((ks.take p).filter fun k => !P k).length =
        q + (((ks.take p).filter fun k => !P k).length + 1) by omega]

theorem filter_take_get (P : Nat → Bool) :
    ∀ (l : List Nat) (p : Nat) (hp : p < l.length), P l[p] = false →
      (l.filter fun k => !P k)[((l.take p).filter fun k => !P k).length]? = some l[p]
  | [], _, hp, _ => absurd hp (by simp)
  | k :: ks, 0, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp [h]
  | k :: ks, p + 1, hp, h => by
    simp only [List.getElem_cons_succ] at h ⊢
    have ih := filter_take_get P ks p (by simpa using hp) h
    simp only [List.take_succ_cons, List.filter_cons]
    split
    · simpa using ih
    · exact ih

/-! ### A valuation of the lifted numbering -/

theorem exists_val (cN oN : Nat → Nat) (n b : Nat) (injc : ∀ o o', o < n → o' < n → cN o = cN o' → o = o')
    (injo : ∀ q q', q < b → q' < b → oN q = oN q' → q = q') (disj : ∀ o q, o < n → q < b → cN o ≠ oN q)
    (srt : Nat → SortId) (V W : Nat → Term (Sig y)) (hV : ∀ o, o < n → HasSort (V o) (srt (cN o)))
    (hW : ∀ q, q < b → HasSort (W q) (srt (oN q))) :
    ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (srt j)) ∧ (∀ o, o < n → η (cN o) = V o) ∧
      ∀ q, q < b → η (oN q) = W q := by
  classical
  let η : Nat → Term (Sig y) := fun j =>
    if h : ∃ o, o < n ∧ cN o = j then V (Classical.choose h)
    else if h' : ∃ q, q < b ∧ oN q = j then W (Classical.choose h') else .var ⟨j, srt j⟩
  refine ⟨η, fun j => ?_, fun o ho => ?_, fun q hq => ?_⟩
  · simp only [η]
    split
    · next h =>
      have hs := Classical.choose_spec h
      generalize Classical.choose h = c at hs ⊢
      obtain ⟨h1, h2⟩ := hs
      subst h2
      exact hV c h1
    · split
      · next h h' =>
        have hs := Classical.choose_spec h'
        generalize Classical.choose h' = c at hs ⊢
        obtain ⟨h1, h2⟩ := hs
        subst h2
        exact hW c h1
      · exact .var _
  · have h : ∃ o', o' < n ∧ cN o' = cN o := ⟨o, ho, rfl⟩
    simp only [η]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have := Classical.choose_spec h
    rw [injc _ _ this.1 ho this.2]
  · have hn : ¬ ∃ o, o < n ∧ cN o = oN q := fun ⟨o, ho, he⟩ => disj o q ho hq he
    have h : ∃ q', q' < b ∧ oN q' = oN q := ⟨q, hq, rfl⟩
    simp only [η]
    rw [dite_eq_right_of_eq_false (eq_false hn), dite_eq_left_of_eq_true (eq_true h)]
    have := Classical.choose_spec h
    rw [injo _ _ this.1 hq this.2]

end Tamarin.MaudeVariants
