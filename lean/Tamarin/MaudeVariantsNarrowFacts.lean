import Tamarin.MaudeVariantsNarrowReduce

/-!
# Bookkeeping of a narrowing step

The variables of a dag by first occurrence (`dfsVars`), tables built by
setting entries (`setIfInBounds` folds), and what they give for a frame
(`Frame.of`), a site (`Site.of`, checked by `Site.covers`) and the embedding
of a site's bindings in the tuple of the term (`Embedding.of`).
-/
namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-! ### Variables by first occurrence -/

/-- `out` extends `acc` by the members of `S` not in `acc`, each once. -/
def Extends (acc out : List Nat) (S : Nat → Prop) : Prop :=
  ∃ ext, out = acc ++ ext ∧ ext.Nodup ∧ ∀ x, x ∈ ext ↔ (S x ∧ x ∉ acc)

theorem Extends.refl (acc : List Nat) {S : Nat → Prop} (h : ∀ x, S x → x ∈ acc) : Extends acc acc S :=
  ⟨[], by simp, .nil, fun x => by simp only [List.not_mem_nil, false_iff, not_and, Classical.not_not]; exact h x⟩

theorem Extends.trans {a b c : List Nat} {S T : Nat → Prop} (h1 : Extends a b S) (h2 : Extends b c T) :
    Extends a c (fun x => S x ∨ T x) := by
  obtain ⟨e1, rfl, n1, m1⟩ := h1
  obtain ⟨e2, rfl, n2, m2⟩ := h2
  refine ⟨e1 ++ e2, by simp, List.nodup_append.mpr ⟨n1, n2, fun p hp q hq hpq => ?_⟩, fun x => ?_⟩
  · subst hpq; exact ((m2 p).mp hq).2 (List.mem_append_right _ hp)
  · rw [List.mem_append, m1, m2]
    constructor
    · rintro (⟨hs, ha⟩ | ⟨ht, hb⟩)
      · exact ⟨.inl hs, ha⟩
      · exact ⟨.inr ht, fun h => hb (List.mem_append_left _ h)⟩
    · rintro ⟨hs | ht, ha⟩
      · exact .inl ⟨hs, ha⟩
      · by_cases he : x ∈ e1
        · exact .inl ((m1 x).mp he)
        · exact .inr ⟨ht, fun h => (List.mem_append.mp h).elim ha he⟩

theorem Extends.congr {a b : List Nat} {S T : Nat → Prop} (h : Extends a b S) (st : ∀ x, S x ↔ T x) :
    Extends a b T := by
  obtain ⟨e, rfl, n, m⟩ := h
  exact ⟨e, rfl, n, fun x => by rw [m, st]⟩

theorem Extends.mem {a b : List Nat} {S : Nat → Prop} (h : Extends a b S) (x : Nat) : x ∈ b ↔ x ∈ a ∨ S x := by
  obtain ⟨e, rfl, -, m⟩ := h
  rw [List.mem_append, m]
  by_cases ha : x ∈ a <;> simp [ha]

theorem Extends.nodup {a b : List Nat} {S : Nat → Prop} (h : Extends a b S) (ha : a.Nodup) : b.Nodup := by
  obtain ⟨e, rfl, n, m⟩ := h
  exact List.nodup_append.mpr ⟨ha, n, fun p hp q hq hpq => by subst hpq; exact ((m p).mp hq).2 hp⟩

theorem dfsVars_extends (d : D y) : ∀ acc : Array Nat, Extends acc.toList (dfsVars acc d).toList (· ∈ d.vars) := by
  induction d using Dag.induct' with
  | var i =>
    intro acc
    simp only [dfsVars]
    split
    · next h =>
      exact Extends.refl _ fun x hx => by
        simp only [Dag.vars, List.mem_singleton] at hx; subst hx; simpa using h
    · next h =>
      refine ⟨[i], by simp, by simp, fun x => ?_⟩
      simp only [List.mem_singleton, Dag.vars]
      constructor
      · rintro rfl; exact ⟨rfl, by simpa using h⟩
      · exact fun h => h.1
  | atom a => intro acc; simp only [dfsVars]; exact Extends.refl _ fun x hx => by simp [Dag.vars] at hx
  | free f args ih =>
    intro acc
    simp only [dfsVars]
    have := foldl_extends args ih acc
    simp only [List.foldl_attach] at this ⊢
    refine this.congr fun x => ?_
    rw [Dag.vars_free, List.mem_flatMap]
  | comm f a b ia ib =>
    intro acc
    simp only [dfsVars]
    refine ((ia acc).trans (ib _)).congr fun x => ?_
    simp [Dag.vars]
  | ac f args ih =>
    intro acc
    simp only [dfsVars]
    have := foldl_extends args ih acc
    simp only [List.foldl_attach] at this ⊢
    refine this.congr fun x => ?_
    rw [Dag.vars_ac, List.mem_flatMap]
where
  foldl_extends (args : List (D y)) (ih : ∀ d ∈ args, ∀ acc : Array Nat,
      Extends acc.toList (dfsVars acc d).toList (· ∈ d.vars)) :
      ∀ acc : Array Nat, Extends acc.toList (args.foldl dfsVars acc).toList (fun x => ∃ d ∈ args, x ∈ d.vars) := by
    induction args with
    | nil => intro acc; exact Extends.refl _ fun x hx => by simp at hx
    | cons d ds ihs =>
      intro acc
      simp only [List.foldl_cons]
      refine ((ih d List.mem_cons_self acc).trans
        (ihs (fun e he => ih e (List.mem_cons_of_mem _ he)) _)).congr fun x => ?_
      simp

theorem foldl_dfsVars_extends (ds : List (D y)) :
    ∀ acc : Array Nat, Extends acc.toList (ds.foldl dfsVars acc).toList (fun x => ∃ d ∈ ds, x ∈ d.vars) :=
  dfsVars_extends.foldl_extends ds fun d _ => dfsVars_extends d

/-! ### Tables built by setting entries -/

theorem size_foldl_set {β α : Type} (key : β → Nat) (val : β → α) :
    ∀ (l : List β) (a : Array α), (l.foldl (fun a b => a.setIfInBounds (key b) (val b)) a).size = a.size
  | [], a => rfl
  | b :: l, a => by simp only [List.foldl_cons]; rw [size_foldl_set key val l]; simp

theorem getElem?_foldl_set_other {β α : Type} (key : β → Nat) (val : β → α) :
    ∀ (l : List β) (a : Array α) (k : Nat), k ∉ l.map key →
      (l.foldl (fun a b => a.setIfInBounds (key b) (val b)) a)[k]? = a[k]?
  | [], a, k, _ => rfl
  | b :: l, a, k, hk => by
    simp only [List.foldl_cons]
    rw [getElem?_foldl_set_other key val l _ k (fun h => hk (List.mem_cons_of_mem _ h)),
      Array.getElem?_setIfInBounds]
    have : key b ≠ k := fun h => hk (by simp [h])
    simp [this]

theorem getElem?_foldl_set {β α : Type} (key : β → Nat) (val : β → α) :
    ∀ (l : List β) (a : Array α), (l.map key).Nodup → ∀ b ∈ l, key b < a.size →
      (l.foldl (fun a b => a.setIfInBounds (key b) (val b)) a)[key b]? = some (val b)
  | [], _, _, _, h, _ => absurd h List.not_mem_nil
  | c :: l, a, nd, b, hb, hlt => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [getElem?_foldl_set_other key val l _ _ nd.1, Array.getElem?_setIfInBounds]
      simp [hlt]
    · exact getElem?_foldl_set key val l _ nd.2 b hb (by simpa using hlt)

/-! ### Pigeonholes -/

theorem nodup_of_subset_length {l₁ l₂ : List Nat} (n₁ : l₁.Nodup) (sub : ∀ x ∈ l₁, x ∈ l₂)
    (len : l₂.length ≤ l₁.length) : l₂.Nodup := by
  suffices key : ∀ (l₂ l₁ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
      l₁.length ≤ l₂.length ∧ (¬ l₂.Nodup → l₁.length < l₂.length) by
    exact Classical.byContradiction fun h => by
      have := (key l₂ l₁ n₁ sub).2 h
      omega
  intro l₂
  induction l₂ with
  | nil => intro l₁ _ sub; cases l₁ with
    | nil => simp
    | cons x _ => exact absurd (sub x List.mem_cons_self) List.not_mem_nil
  | cons b l₂ ih =>
    intro l₁ n₁ sub
    have ne : (l₁.erase b).Nodup := n₁.erase b
    have sub' : ∀ x ∈ l₁.erase b, x ∈ l₂ := by
      intro x hx
      have hxb : x ≠ b := fun h => by subst h; exact (List.Nodup.not_mem_erase n₁) hx
      rcases List.mem_cons.mp (sub x (List.mem_of_mem_erase hx)) with h | h
      · exact absurd h hxb
      · exact h
    have hlen : l₁.length ≤ (l₁.erase b).length + 1 := by
      rw [List.length_erase]; split <;> omega
    obtain ⟨le, lt⟩ := ih _ ne sub'
    refine ⟨by simp; omega, fun nd => ?_⟩
    simp only [List.nodup_cons] at nd
    rcases Classical.em (b ∈ l₂) with hb | hb'
    rotate_left
    · have nd : ¬ l₂.Nodup := fun h => nd ⟨hb', h⟩
      have := lt nd; simp; omega
    · have sub2 : ∀ x ∈ l₁, x ∈ l₂ := fun x hx => by
        rcases List.mem_cons.mp (sub x hx) with h | h
        · subst h; exact hb
        · exact h
      have := (ih l₁ n₁ sub2).1
      simp; omega

end Tamarin.MaudeVariants

namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

theorem length_le_of_subset {l₁ l₂ : List Nat} (n₁ : l₁.Nodup) (sub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₂ generalizing l₁ with
  | nil => cases l₁ with
    | nil => simp
    | cons x _ => exact absurd (sub x List.mem_cons_self) List.not_mem_nil
  | cons b l₂ ih =>
    have sub' : ∀ x ∈ l₁.erase b, x ∈ l₂ := by
      intro x hx
      have hxb : x ≠ b := fun h => by subst h; exact (List.Nodup.not_mem_erase n₁) hx
      rcases List.mem_cons.mp (sub x (List.mem_of_mem_erase hx)) with h | h
      · exact absurd h hxb
      · exact h
    have := ih (n₁.erase b) sub'
    rw [List.length_erase] at this
    simp only [List.length_cons]
    split at this <;> omega

/-- What a frame keeps of its variant: the variables of the variant, each
once, those of the term first, and the place of each. -/
structure FrameOk (fr : Frame y) : Prop where
  nodup : fr.tv.toList.Nodup
  mem : ∀ x, x ∈ fr.tv.toList ↔ x ∈ fr.v.term.vars ∨ ∃ d ∈ fr.v.subst.toList, x ∈ d.vars
  nInt_le : fr.nInt ≤ fr.tv.size
  term : ∀ x, x ∈ fr.v.term.vars ↔ ∃ p, p < fr.nInt ∧ fr.tv[p]? = some x
  idx : ∀ p (h : p < fr.tv.size), fr.tvIdx.getD fr.tv[p] 0 = p
  below : ∀ x ∈ fr.tv.toList, x < fr.v.sorts.size

theorem below_spec {v : Variant y} (h : v.below = true) :
    (∀ x ∈ v.term.vars, x < v.sorts.size) ∧ ∀ d ∈ v.subst.toList, ∀ x ∈ d.vars, x < v.sorts.size := by
  simp only [Variant.below, Bool.and_eq_true, Dag.allVars_eq, List.all_eq_true, decide_eq_true_eq,
    Array.all_eq_true] at h
  refine ⟨h.1, fun d hd x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact h.2 i (by simpa using hi) x hx

theorem Frame.of_ok {v : Variant y} (hb : v.below = true) : FrameOk (Frame.of v) := by
  have e1 := dfsVars_extends v.term #[]
  have e2 := foldl_dfsVars_extends v.subst.toList (dfsVars #[] v.term)
  rw [Array.foldl_toList] at e2
  have e12 := e1.trans e2
  have nd : (v.subst.foldl dfsVars (dfsVars #[] v.term)).toList.Nodup := e12.nodup (by simp)
  obtain ⟨ext, hext, -, -⟩ := e2
  have bnd := below_spec hb
  have mem : ∀ x, x ∈ (v.subst.foldl dfsVars (dfsVars #[] v.term)).toList ↔
      x ∈ v.term.vars ∨ ∃ d ∈ v.subst.toList, x ∈ d.vars := fun x => by
    rw [e12.mem]; simp
  have tsize : (dfsVars #[] v.term).size ≤ (v.subst.foldl dfsVars (dfsVars #[] v.term)).size := by
    have := congrArg List.length hext; simp at this; omega
  refine ⟨nd, mem, tsize, fun x => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · show x ∈ v.term.vars ↔ ∃ p, p < (dfsVars #[] v.term).size ∧ (v.subst.foldl dfsVars (dfsVars #[] v.term))[p]? = some x
    simp only [← Array.getElem?_toList, hext]
    have := e1.mem x
    simp only [List.not_mem_nil, false_or] at this
    rw [← this, List.mem_iff_getElem?]
    constructor
    · rintro ⟨p, hp⟩
      have hlt : p < (dfsVars #[] v.term).size := by
        have := (List.getElem?_eq_some_iff.mp hp).1; simpa using this
      exact ⟨p, hlt, by rw [List.getElem?_append_left (by simpa using hlt)]; exact hp⟩
    · rintro ⟨p, hlt, hp⟩
      exact ⟨p, by rw [List.getElem?_append_left (by simpa using hlt)] at hp; exact hp⟩
  · show (Frame.of v).tvIdx.getD _ 0 = p
    simp only [Frame.of]
    rw [← Array.foldl_toList, Array.toList_zipIdx]
    have key := getElem?_foldl_set (fun (q : Nat × Nat) => q.1) (fun q => q.2)
      (v.subst.foldl dfsVars (dfsVars #[] v.term)).toList.zipIdx (Array.replicate v.sorts.size 0)
      (by rw [List.zipIdx_map_fst]; exact nd) ((v.subst.foldl dfsVars (dfsVars #[] v.term))[p], p)
      (List.mem_zipIdx_iff_getElem?.mpr (by simp only [Array.getElem?_toList]; exact Array.getElem?_eq_getElem hp))
      (by
        have hm : (v.subst.foldl dfsVars (dfsVars #[] v.term))[p] ∈ (v.subst.foldl dfsVars (dfsVars #[] v.term)).toList :=
          Array.getElem_mem_toList hp
        rcases (mem _).mp hm with h | ⟨d, hd, h⟩
        · simpa using bnd.1 _ h
        · simpa using bnd.2 d hd _ h)
    rw [Array.getD_eq_getD_getElem?]
    exact (congrArg (·.getD 0) key).trans rfl
  · rcases (mem x).mp hx with h | ⟨d, hd, h⟩
    · exact bnd.1 x h
    · exact bnd.2 d hd x h

end Tamarin.MaudeVariants
