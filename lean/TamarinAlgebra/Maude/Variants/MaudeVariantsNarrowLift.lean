import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowStep

/-!
# The unifier of the variant's problem from a canonical answer

`lift` numbers the variables of a canonical answer and the variables of the
variant outside the subterm apart (`lift.merge`), and gives the images of the
equation's variables and of the variant's. Under a valuation of the answer's
variables and of the variant's term variables outside the subterm, there is a
valuation of the lifted numbering that gives the lifted images the same
values (`lift_spec`).
-/
namespace TamarinAlgebra.MaudeVariants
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

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ z ∈ l, f x = f z → x = z) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, inj, nd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd ⊢
    refine ⟨fun ⟨b, hb, he⟩ => nd.1 ?_, nodup_map_on (fun x hx z hz => inj x (List.mem_cons_of_mem _ hx) z
      (List.mem_cons_of_mem _ hz)) nd.2⟩
    rw [← inj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he]; exact hb

theorem filter_zipIdx_fst (P : Nat → Bool) :
    ∀ (l : List Nat) (n : Nat), ((l.zipIdx n).filter fun x => P x.1).map Prod.fst = l.filter P
  | [], _ => rfl
  | k :: ks, n => by
    simp only [List.zipIdx_cons, List.filter_cons]
    split <;> simp_all [filter_zipIdx_fst P ks (n + 1)]

theorem tfold_length (P : Nat → Bool) (X : Nat → D y) (Y : Nat → D y) :
    ∀ (l : List Nat) (q : Nat), (tfold P X Y l q).length = l.length
  | [], _ => rfl
  | k :: ks, q => by simp only [tfold]; split <;> simp [tfold_length P X Y ks]

theorem inSub_spec (cs : Array Nat) (N : Nat) (csnd : cs.toList.Nodup) (k : Nat) (hk : k < N) :
    (Array.foldl (fun b k => b.setIfInBounds k true) (Array.replicate N false) cs).getD k false = true ↔
      k ∈ cs.toList := by
  rw [← Array.foldl_toList, Array.getD_eq_getD_getElem?]
  by_cases hm : k ∈ cs.toList
  · have := getElem?_foldl_set (fun k => k) (fun _ => true) cs.toList (Array.replicate N false)
      (by simpa using csnd) k hm (by simpa using hk)
    rw [this]; simp [hm]
  · have := getElem?_foldl_set_other (fun k => k) (fun _ => true) cs.toList (Array.replicate N false) k
      (by simpa using hm)
    rw [this]; simp [hm, hk]

theorem canonIdx_spec (cs : Array Nat) (N : Nat) (csnd : cs.toList.Nodup) (hb : ∀ k ∈ cs.toList, k < N) :
    ∀ i (hi : i < cs.size),
      (Array.foldl (fun (acc : Array Nat) (x : Nat × Nat) => acc.setIfInBounds x.fst x.snd)
        (Array.replicate N 0) cs.zipIdx).getD cs[i] 0 = i := by
  intro i hi
  rw [← Array.foldl_toList, Array.toList_zipIdx, Array.getD_eq_getD_getElem?]
  have := getElem?_foldl_set Prod.fst Prod.snd cs.toList.zipIdx (Array.replicate N 0)
    (by rw [List.zipIdx_map_fst]; exact csnd) (cs[i], i)
    (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
    (by simpa using hb _ (Array.getElem_mem_toList hi))
  simp only at this
  rw [this]; rfl

theorem lift_spec {fr : Frame y} (fo : FrameOk fr) {ne : Nat} {cs : Array Nat} (csnd : cs.toList.Nodup)
    (cssub : ∀ k ∈ cs.toList, k ∈ fr.tv.toList) {a : CAnswer y}
    (hvars : ∀ i (h : i < a.imgs.size), ∀ j ∈ (a.imgs[i]).vars, j < a.sorts.size) (horig : a.origin.size = a.sorts.size)
    {κ δ : Nat → Term (Sig y)} (hκc : ∀ o, o < a.sorts.size → HasSort (κ o) (a.sorts.getD o .msg))
    (hκo : ∀ p (hp : p < fr.tv.size), p < fr.nInt → HasSort (κ (a.sorts.size + p)) (fr.v.sortFn fr.tv[p]))
    (hδ : ∀ j, HasSort (δ j) (fr.v.sortFn j)) :
    ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) ((lift fr ne cs a).2.2.getD j .msg)) ∧
      (∀ j, j < ne → (hj : j < a.imgs.size) →
        Dag.eval η ((lift fr ne cs a).1.getD j (.var 0)) = Dag.eval κ a.imgs[j]) ∧
      (lift fr ne cs a).2.1.size = fr.tv.size ∧
      ∀ p (hp : p < fr.tv.size),
        (∀ i (hi : i < cs.size), cs[i] = fr.tv[p] → (h : ne + i < a.imgs.size) →
          Dag.eval η ((lift fr ne cs a).2.1.getD p (.var 0)) = Dag.eval κ a.imgs[ne + i]) ∧
        (fr.tv[p] ∉ cs.toList → p < fr.nInt →
          Dag.eval η ((lift fr ne cs a).2.1.getD p (.var 0)) = κ (a.sorts.size + p)) ∧
        (fr.tv[p] ∉ cs.toList → fr.nInt ≤ p → Dag.eval η ((lift fr ne cs a).2.1.getD p (.var 0)) = δ fr.tv[p]) := by
  unfold lift
  dsimp only
  generalize hS : Array.foldl (fun b k => b.setIfInBounds k true) (Array.replicate fr.v.sorts.size false) cs = inSub
  generalize hA : Array.map (fun j => if j < ne then j else if j < ne + cs.size then
    ne + fr.tvIdx.getD (cs.getD (j - ne) 0) 0 else j + (fr.tv.size - cs.size)) a.origin = A
  generalize hB : Array.map (fun x => ne + x.snd) (Array.filter (fun x => !inSub.getD x.fst false) fr.tv.zipIdx) = B
  generalize hM : lift.merge A B (A.size + B.size + 1) 0 0 0 #[] #[] = M
  generalize hI : Array.foldl (fun (acc : Array Nat) (x : Nat × Nat) => acc.setIfInBounds x.fst x.snd)
    (Array.replicate fr.v.sorts.size 0) cs.zipIdx = cI
  generalize hO : Array.filter (fun k => !inSub.getD k false) fr.tv = OV
  generalize hT : (Array.foldl (fun (x : Array (D y) × Nat) k => if inSub.getD k false = true then
    (x.fst.push (rename (fun x => M.fst.getD x 0) (a.imgs.getD (ne + cI.getD k 0) (Dag.var 0))), x.snd)
    else (x.fst.push (Dag.var (M.snd.getD x.snd 0)), x.snd + 1)) (#[], 0) fr.tv).fst = T
  generalize hS1 : Array.foldl (fun (acc : Array SortId) (x : SortId × Nat) => acc.setIfInBounds (M.fst.getD x.snd 0) x.fst)
    (Array.replicate (A.size + B.size) SortId.msg) a.sorts.zipIdx = S1
  generalize hS2 : Array.foldl (fun (acc : Array SortId) (x : Nat × Nat) =>
    acc.setIfInBounds (M.snd.getD x.snd 0) (fr.v.sortFn x.fst)) S1 OV.zipIdx = S
  have hAs : A.size = a.sorts.size := by rw [← hA, Array.size_map, horig]
  have hOVs : OV.size = B.size := by
    have e1 : OV.toList = fr.tv.toList.filter (fun k => !inSub.getD k false) := by rw [← hO, Array.toList_filter]
    have e2 : B.toList = ((fr.tv.toList.zipIdx).filter (fun x => !inSub.getD x.1 false)).map (fun x => ne + x.2) := by
      rw [← hB, Array.toList_map, Array.toList_filter, Array.toList_zipIdx]
    rw [← Array.length_toList, ← Array.length_toList, e1, e2, List.length_map,
      ← filter_zipIdx_fst (fun k => !inSub.getD k false) fr.tv.toList 0, List.length_map]
  obtain ⟨m1, m2, mnd, mlt⟩ := merge_ok A B
  rw [hM] at m1 m2 mnd mlt
  have nd1 : M.1.toList.Nodup := (List.nodup_append.mp mnd).1
  have nd2 : M.2.toList.Nodup := (List.nodup_append.mp mnd).2.1
  have dj := (List.nodup_append.mp mnd).2.2
  have below : ∀ k ∈ fr.tv.toList, k < fr.v.sorts.size := fo.below
  have hSin : ∀ k, k < fr.v.sorts.size → (inSub.getD k false = true ↔ k ∈ cs.toList) := by
    intro k hk; rw [← hS]; exact inSub_spec cs _ csnd k hk
  have hcI : ∀ i (hi : i < cs.size), cI.getD cs[i] 0 = i := by
    rw [← hI]; exact canonIdx_spec cs _ csnd (fun k hk => below k (cssub k hk))
  have hTl : T.toList = tfold (fun k => inSub.getD k false)
      (fun k => rename (fun x => M.fst.getD x 0) (a.imgs.getD (ne + cI.getD k 0) (Dag.var 0)))
      (fun q => Dag.var (M.snd.getD q 0)) fr.tv.toList 0 := by
    rw [← hT, ← Array.foldl_toList]
    have := foldl_tfold (fun k => inSub.getD k false)
      (fun k => rename (fun x => M.fst.getD x 0) (a.imgs.getD (ne + cI.getD k 0) (Dag.var 0)))
      (fun q => Dag.var (M.snd.getD q 0)) fr.tv.toList #[] 0
    simpa using this
  -- the numbering
  have g1 : ∀ o (ho : o < M.1.size), M.1.getD o 0 = M.1[o] := fun o ho => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ho]; rfl
  have g2 : ∀ q (hq : q < M.2.size), M.2.getD q 0 = M.2[q] := fun q hq => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq]; rfl
  have injc : ∀ o o', o < a.sorts.size → o' < a.sorts.size → M.1.getD o 0 = M.1.getD o' 0 → o = o' := by
    intro o o' ho ho' he
    rw [g1 o (by omega), g1 o' (by omega)] at he
    exact (List.Nodup.getElem_inj nd1 (i := o) (j := o') (hi := by simp; omega) (hj := by simp; omega)).mp
      (by simpa using he)
  have injo : ∀ q q', q < OV.size → q' < OV.size → M.2.getD q 0 = M.2.getD q' 0 → q = q' := by
    intro q q' hq hq' he
    rw [g2 q (by omega), g2 q' (by omega)] at he
    exact (List.Nodup.getElem_inj nd2 (i := q) (j := q') (hi := by simp; omega) (hj := by simp; omega)).mp
      (by simpa using he)
  have disj : ∀ o q, o < a.sorts.size → q < OV.size → M.1.getD o 0 ≠ M.2.getD q 0 := by
    intro o q ho hq he
    rw [g1 o (by omega), g2 q (by omega)] at he
    exact dj _ (Array.getElem_mem_toList (xs := M.1) (i := o) (by omega)) _
      (Array.getElem_mem_toList (xs := M.2) (i := q) (by omega)) he
  have lt1 : ∀ o, o < a.sorts.size → M.1.getD o 0 < A.size + B.size := fun o ho => by
    rw [g1 o (by omega)]; exact mlt _ (List.mem_append_left _ (Array.getElem_mem_toList (xs := M.1) (i := o) (by omega)))
  have lt2 : ∀ q, q < OV.size → M.2.getD q 0 < A.size + B.size := fun q hq => by
    rw [g2 q (by omega)]; exact mlt _ (List.mem_append_right _ (Array.getElem_mem_toList (xs := M.2) (i := q) (by omega)))
  -- the sorts
  have hS1size : S1.size = A.size + B.size := by
    rw [← hS1, ← Array.foldl_toList]
    have := size_foldl_set (fun (x : SortId × Nat) => M.1.getD x.2 0) Prod.fst a.sorts.toList.zipIdx
      (Array.replicate (A.size + B.size) SortId.msg)
    simpa using this
  have keys1 : ((a.sorts.toList.zipIdx).map fun (x : SortId × Nat) => M.1.getD x.2 0).Nodup := by
    rw [show ((a.sorts.toList.zipIdx).map fun (x : SortId × Nat) => M.1.getD x.2 0) =
      (a.sorts.toList.zipIdx.map Prod.snd).map (fun o => M.1.getD o 0) by rw [List.map_map]; rfl,
      List.zipIdx_map_snd]
    refine nodup_map_on (fun o ho o' ho' he => injc o o' ?_ ?_ he) (List.nodup_range' _ (by omega))
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ho; simp; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ho'; simp; omega
  have keys2 : ((OV.toList.zipIdx).map fun (x : Nat × Nat) => M.2.getD x.2 0).Nodup := by
    rw [show ((OV.toList.zipIdx).map fun (x : Nat × Nat) => M.2.getD x.2 0) =
      (OV.toList.zipIdx.map Prod.snd).map (fun q => M.2.getD q 0) by rw [List.map_map]; rfl,
      List.zipIdx_map_snd]
    refine nodup_map_on (fun q hq q' hq' he => injo q q' ?_ ?_ he) (List.nodup_range' _ (by omega))
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq; simp at hi ⊢; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq'; simp at hi ⊢; omega
  have sortC : ∀ o, o < a.sorts.size → S.getD (M.1.getD o 0) .msg = a.sorts.getD o .msg := by
    intro o ho
    rw [← hS2, ← Array.foldl_toList, Array.toList_zipIdx, Array.getD_eq_getD_getElem?]
    rw [getElem?_foldl_set_other (fun (x : Nat × Nat) => M.2.getD x.2 0) (fun x => fr.v.sortFn x.1)
      OV.toList.zipIdx S1 _ ?_]
    · rw [← hS1, ← Array.foldl_toList, Array.toList_zipIdx]
      rw [getElem?_foldl_set (fun (x : SortId × Nat) => M.1.getD x.2 0) Prod.fst a.sorts.toList.zipIdx _ keys1
        (a.sorts[o], o) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ho])) (by simpa using lt1 o ho)]
      simp [Array.getD_eq_getD_getElem?, ho]
    · intro hm
      obtain ⟨⟨k, q⟩, hq, he⟩ := List.mem_map.mp hm
      have hq' := (List.mem_zipIdx_iff_getElem?.mp hq)
      have : q < OV.size := by have := (List.getElem?_eq_some_iff.mp hq').1; simpa using this
      exact disj o q ho this he.symm
  have sortO : ∀ q (hq : q < OV.size), S.getD (M.2.getD q 0) .msg = fr.v.sortFn OV[q] := by
    intro q hq
    rw [← hS2, ← Array.foldl_toList, Array.toList_zipIdx, Array.getD_eq_getD_getElem?]
    rw [getElem?_foldl_set (fun (x : Nat × Nat) => M.2.getD x.2 0) (fun x => fr.v.sortFn x.1) OV.toList.zipIdx S1
      keys2 (OV[q], q) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hq])) (by rw [hS1size]; exact lt2 q hq)]
    rfl
  -- the outside variables
  have ovmem : ∀ q (hq : q < OV.size), ∃ p, ∃ hp : p < fr.tv.size, fr.tv[p] = OV[q] ∧ fr.tvIdx.getD OV[q] 0 = p := by
    intro q hq
    have hm : OV[q] ∈ fr.tv.toList := by
      have e1 : OV.toList = fr.tv.toList.filter (fun k => !inSub.getD k false) := by rw [← hO, Array.toList_filter]
      have := Array.getElem_mem_toList (xs := OV) hq
      rw [e1] at this
      exact (List.mem_filter.mp this).1
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hm
    refine ⟨p, by simpa using hp, by simpa using hpe, ?_⟩
    have hpe' : fr.tv[p]'(by simpa using hp) = OV[q] := by simpa using hpe
    rw [← fo.idx p (by simpa using hp), hpe']
  let W : Nat → Term (Sig y) := fun q => if hq : q < OV.size then
    (if fr.tvIdx.getD OV[q] 0 < fr.nInt then κ (a.sorts.size + fr.tvIdx.getD OV[q] 0) else δ OV[q]) else .var ⟨0, .msg⟩
  obtain ⟨η, hη, hηc, hηo⟩ := exists_val (fun o => M.1.getD o 0) (fun q => M.2.getD q 0) a.sorts.size OV.size
    injc injo disj (fun j => S.getD j .msg) κ W
    (fun o ho => by rw [sortC o ho]; exact hκc o ho)
    (fun q hq => by
      simp only [W]
      rw [dite_eq_left_of_eq_true (eq_true hq)]
      rw [sortO q hq]
      obtain ⟨p, hp, hpe, hidx⟩ := ovmem q hq
      rw [hidx]
      split
      · next hn => rw [← hpe]; exact hκo p hp hn
      · exact hδ _)
  have evalc : ∀ d : D y, (∀ j ∈ d.vars, j < a.sorts.size) →
      Dag.eval η (rename (fun x => M.fst.getD x 0) d) = Dag.eval κ d := by
    intro d hd
    rw [eval_rename]
    exact Dag.eval_congr d fun j hj => hηc j (hd j hj)
  have Tget : ∀ p (hp : p < fr.tv.size), T.getD p (Dag.var 0) =
      if inSub.getD fr.tv[p] false = true then
        rename (fun x => M.fst.getD x 0) (a.imgs.getD (ne + cI.getD fr.tv[p] 0) (Dag.var 0))
      else Dag.var (M.snd.getD (0 + ((fr.tv.toList.take p).filter fun k => !inSub.getD k false).length) 0) := by
    intro p hp
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hTl,
      tfold_get _ _ _ fr.tv.toList 0 p (by simpa using hp)]
    simp
  refine ⟨η, hη, fun j hj hjs => ?_, ?_, fun p hp => ⟨fun i hi heq hsz => ?_, fun hn hlt => ?_, fun hn hge => ?_⟩⟩
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_extract]
    have hjm : j < min ne a.imgs.size := by omega
    simp only [Nat.sub_zero, Nat.zero_add, hjm, ↓reduceIte]
    rw [Array.getElem?_eq_getElem hjs]
    exact evalc _ (hvars j hjs)
  · rw [← Array.length_toList, hTl, tfold_length]; simp
  · rw [Tget p hp]
    have hin : inSub.getD fr.tv[p] false = true :=
      (hSin _ (below _ (Array.getElem_mem_toList hp))).mpr (heq ▸ Array.getElem_mem_toList hi)
    simp only [hin, ↓reduceIte]
    rw [← heq, hcI i hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz]
    exact evalc _ (hvars _ hsz)
  all_goals
    rw [Tget p hp]
    have hk : inSub.getD fr.tv[p] false = false := by
      cases h : inSub.getD fr.tv[p] false
      · rfl
      · exact absurd ((hSin _ (below _ (Array.getElem_mem_toList hp))).mp h) hn
    simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Dag.eval_var]
    have hft := filter_take_get (fun k => inSub.getD k false) fr.tv.toList p (by simpa using hp)
      (by simpa using hk)
    have e1 : OV.toList = fr.tv.toList.filter (fun k => !inSub.getD k false) := by rw [← hO, Array.toList_filter]
    rw [← e1, Array.getElem?_toList] at hft
    have hcnt := (Array.getElem?_eq_some_iff.mp hft).1
    have hov : OV[((fr.tv.toList.take p).filter fun k => !inSub.getD k false).length] = fr.tv[p] := by
      have := (Array.getElem?_eq_some_iff.mp hft).2
      simpa using this
    rw [hηo _ hcnt]
    simp only [W]
    rw [dite_eq_left_of_eq_true (eq_true hcnt), hov, fo.idx p hp]
  · simp only [hlt, ↓reduceIte]
  · have : ¬ p < fr.nInt := by omega
    simp only [this, ↓reduceIte]

end TamarinAlgebra.MaudeVariants
