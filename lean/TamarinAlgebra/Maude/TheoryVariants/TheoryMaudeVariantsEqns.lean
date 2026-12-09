import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsPre

/-!
# The equations of `answer`

Each equation of `theoryOf` is determined by its index, and the slots of its
left side are below the number of its sorts.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting

variable {y : Syms}

/-! ### Slots under normalisation -/

private theorem mem_flatMap_flat (f : (Sig y).ACSym) :
    ∀ (L : List (D y)) (x : Nat), x ∈ (Dag.flat f L).flatMap Dag.vars ↔ x ∈ L.flatMap Dag.vars
  | [], _ => by simp [Dag.flat]
  | d :: rest, x => by
    have ih := mem_flatMap_flat f rest x
    cases d with
    | ac g inner =>
      unfold Dag.flat
      split
      · simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, Dag.vars_ac, ih]
      · simp only [List.flatMap_cons, List.mem_append, ih]
    | _ => simp only [Dag.flat, List.flatMap_cons, List.mem_append, ih]

private theorem mem_vars_norm (r : Ranks (Sig y)) (so : Nat → Option SortId) (d : D y) :
    ∀ x, x ∈ (norm r so d).vars ↔ x ∈ d.vars := by
  induction d using Dag.induct' with
  | var i => simp [norm]
  | atom a => simp [norm]
  | free f args ih =>
    intro x
    simp only [norm, Dag.vars_free, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d, hd, (ih d hd x).mp hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, (ih d hd x).mpr hx⟩
  | comm f a b ia ib =>
    intro x
    simp only [norm, Dag.mkComm]
    split
    · simp only [Dag.vars, List.mem_append, ia, ib]; exact or_comm
    · simp only [Dag.vars, List.mem_append, ia, ib]
  | ac f args ih =>
    intro x
    simp only [norm, Dag.vars_ac, Dag.normAC, KernelList.mergeSort_eq]
    constructor
    · intro h
      obtain ⟨d', hd', hx⟩ := List.mem_flatMap.mp h
      rw [(List.mergeSort_perm _ _).mem_iff] at hd'
      have := (mem_flatMap_flat f _ x).mp (List.mem_flatMap.mpr ⟨d', hd', hx⟩)
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp this
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
      obtain ⟨d, hd, rfl⟩ := he
      exact List.mem_flatMap.mpr ⟨d, hd, (ih d hd x).mp hx⟩
    · intro h
      obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp h
      have : x ∈ (args.attach.map fun ⟨d, _⟩ => norm r so d).flatMap Dag.vars :=
        List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩, (ih d hd x).mpr hx⟩
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp ((mem_flatMap_flat f _ x).mpr this)
      exact List.mem_flatMap.mpr ⟨e, (List.mergeSort_perm _ _).mem_iff.mpr he, hx⟩

/-! ### The slots `dfsVars` collects -/

private theorem mem_foldl_dfsVars (args : List (D y))
    (ih : ∀ d ∈ args, ∀ acc x, x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars) :
    ∀ acc x, x ∈ args.foldl dfsVars acc ↔ x ∈ acc ∨ x ∈ args.flatMap Dag.vars := by
  induction args with
  | nil => simp
  | cons d ds ihs =>
    intro acc x
    rw [List.foldl_cons, ihs (fun d' hd' => ih d' (List.mem_cons_of_mem _ hd')), ih d List.mem_cons_self]
    simp [or_assoc]

private theorem mem_dfsVars (d : D y) :
    ∀ (acc : Array Nat) (x : Nat), x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars := by
  induction d using Dag.induct' with
  | var i =>
    intro acc x
    simp only [dfsVars, Dag.vars, List.mem_singleton]
    split
    · next h =>
      have := Array.contains_iff_mem.mp h
      constructor
      · exact Or.inl
      · rintro (h' | rfl)
        · exact h'
        · exact this
    · simp [Array.mem_push]
  | atom a => simp [dfsVars, Dag.vars]
  | free f args ih =>
    intro acc x
    simp only [dfsVars, List.foldl_attach, Dag.vars_free]
    exact mem_foldl_dfsVars args ih acc x
  | comm f a b ia ib =>
    intro acc x
    simp only [dfsVars, Dag.vars, List.mem_append]
    rw [ib, ia, or_assoc]
  | ac f args ih =>
    intro acc x
    simp only [dfsVars, List.foldl_attach, Dag.vars_ac]
    exact mem_foldl_dfsVars args ih acc x

private theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr' fun z hz => h z (List.mem_cons_of_mem _ hz)]

private theorem vars_rename (θ : Nat → Nat) (d : D y) : (rename θ d).vars = d.vars.map θ := by
  induction d using Dag.induct' with
  | var i => simp [rename, Dag.vars]
  | atom a => simp [rename, Dag.vars]
  | free f args ih =>
    simp only [rename, Dag.vars_free, List.map_flatMap, List.attach_map_val, List.flatMap_map]
    exact flatMap_congr' fun d hd => ih d hd
  | comm f a b ia ib => simp [rename, Dag.vars, ia, ib]
  | ac f args ih =>
    simp only [rename, Dag.vars_ac, List.map_flatMap, List.attach_map_val, List.flatMap_map]
    exact flatMap_congr' fun d hd => ih d hd

/-! ### The renumbering of `mkEqn` -/

private theorem foldl_set_lt (m : Nat) : ∀ (L : List (Nat × Nat)) (a : Array Nat),
    (∀ p ∈ L, p.2 < m) → (∀ (k x : Nat), a[k]? = some x → x < m) →
    ∀ (k x : Nat), (L.foldl (fun a (v, j) => a.setIfInBounds v j) a)[k]? = some x → x < m
  | [], a, _, ha => by simpa using ha
  | (v, j) :: L, a, hL, ha => by
    rw [List.foldl_cons]
    refine foldl_set_lt m L _ (fun p hp => hL p (List.mem_cons_of_mem _ hp)) ?_
    intro k x hk
    rw [Array.getElem?_setIfInBounds] at hk
    split at hk
    · split at hk
      · cases hk; exact hL _ List.mem_cons_self
      · cases hk
    · exact ha k x hk

private theorem getD_lt {a : Array Nat} {m : Nat} (hm : 0 < m) (ha : ∀ (k x : Nat), a[k]? = some x → x < m)
    (k : Nat) : a.getD k 0 < m := by
  unfold Array.getD
  split
  · next h => exact ha k _ (Array.getElem?_eq_getElem h)
  · exact hm

/-- The slots of the left side of an equation that `mkEqn` builds are below
the number of its sorts. -/
theorem mkEqn_lhs_slots (rt : RankTable) (idx : Nat) (sorts : Array SortId) (names : Array Nat)
    (lhs rhs : D y) : ∀ j ∈ (mkEqn rt idx sorts names lhs rhs).lhs.vars,
      j < (mkEqn rt idx sorts names lhs rhs).sorts.size := by
  intro j hj
  simp only [mkEqn, Array.size_map] at hj ⊢
  rw [mem_vars_norm, vars_rename, List.mem_map] at hj
  obtain ⟨v, hv, rfl⟩ := hj
  have hm : 0 < (dfsVars (dfsVars #[] (norm (rt.ranks fun i => names.getD i 0) (fun i => sorts[i]?) lhs))
        (norm (rt.ranks fun i => names.getD i 0) (fun i => sorts[i]?) rhs) ++
      Array.filter (fun i => !(dfsVars (dfsVars #[] (norm (rt.ranks fun i => names.getD i 0)
        (fun i => sorts[i]?) lhs)) (norm (rt.ranks fun i => names.getD i 0) (fun i => sorts[i]?) rhs)).contains i)
        (Array.range sorts.size)).size := by
    rw [Array.size_append]
    have : v ∈ dfsVars (dfsVars #[] (norm (rt.ranks fun i => names.getD i 0) (fun i => sorts[i]?) lhs))
        (norm (rt.ranks fun i => names.getD i 0) (fun i => sorts[i]?) rhs) := by
      rw [mem_dfsVars, mem_dfsVars, mem_vars_norm]
      exact .inl (.inr hv)
    have := Array.size_pos_of_mem this
    omega
  refine getD_lt hm ?_ _
  rw [← Array.foldl_toList]
  refine foldl_set_lt _ _ _ (fun p hp => ?_) (fun k x hk => ?_)
  · obtain ⟨p1, p2⟩ := p
    have := (Array.mem_zipIdx (k := 0) (Array.mem_toList_iff.mp hp)).2.1
    simpa using this
  · rw [Array.getElem?_replicate] at hk
    split at hk
    · cases hk; exact hm
    · cases hk

/-! ### The equations of `theoryOf` -/

/-- An equation of the theory of `answer` is determined by its index. -/
theorem theory_inj {sig w eqs} : ∀ e ∈ (theoryOf sig w eqs).eqs, ∀ e' ∈ (theoryOf sig w eqs).eqs,
    e.idx = e'.idx → e = e' := by
  intro e he e' he' hi
  simp only [theoryOf, Theory.make, eqnsOf, Array.mem_map] at he he'
  obtain ⟨⟨⟨l, r⟩, i⟩, ha, rfl⟩ := he
  obtain ⟨⟨⟨l', r'⟩, i'⟩, ha', rfl⟩ := he'
  have : i = i' := by revert hi; split <;> split <;> exact id
  subst this
  rw [Array.mem_zipIdx_iff_getElem?] at ha ha'
  rw [ha] at ha'
  cases ha'
  rfl

/-- The slots of the left side of an equation of the theory of `answer` are
below the number of its sorts. -/
theorem theory_lhs_slots {sig w eqs} : ∀ e ∈ (theoryOf sig w eqs).eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size := by
  intro e he j hj
  simp only [theoryOf, Theory.make, eqnsOf, Array.mem_map] at he
  obtain ⟨⟨⟨l, r⟩, i⟩, -, rfl⟩ := he
  revert hj
  split <;> exact mkEqn_lhs_slots _ _ _ _ _ _ j

end TamarinAlgebra.TheoryMaudeVariants
