import TamarinAlgebra.Maude.Variants.MaudeVariantsSemantics

/-!
# What the folder of the variant search keeps

The search of Maude's `get variants` listings (`TamarinAlgebra.Maude.Variants.MaudeVariantsSearch`)
drops a variant that a retained one subsumes and evicts retained variants that
a new one subsumes, or whose ancestor was evicted. With the yes of every
subsumption test checked (`Theory.checked`), every variant the search ever
offered is an instance of a variant it retains at the end or of an orphan
(a variant evicted only for its ancestor, `insertVariant`), and the export
checks that every orphan is an instance of a retained variant. Every variant
retained at the end was narrowed and its children were offered
(`Retained.expanded`), with a memo of the search that satisfies whatever the
narrowing step preserves (`Ok`), and it was listed (`Retained.listed`).
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify

variable {y : Syms} [Interrupt]

/-- The yes of a subsumption test of a checked search is an instance relation. -/
theorem subsumesV_sound {th : Theory y} (g : th.Good) {a b : Tuple y} (h : subsumesV th a b = true) :
    a.Inst b := by
  unfold subsumesV at h
  simp only [g.checked, ↓reduceIte] at h
  exact Tuple.subsumesChecked_sound g.sorted h

/-- `c` is an instance of one of the tuples `ts`. -/
def CoveredBy (ts : List (Tuple y)) (c : Tuple y) : Prop := ∃ t ∈ ts, t.Inst c

/-- One step of the eviction loop of `insertVariant`. -/
private def evictStep (th : Theory y) (tup : Tuple y) (anc : List Nat) :
    List Nat × Array (Retained y) × Array (Tuple y) → Retained y → List Nat × Array (Retained y) × Array (Tuple y) :=
  fun (evicted, kept, orphans) e =>
    Interrupt.guard (evicted, kept, orphans) fun _ =>
    if anc.contains e.idx then (evicted, kept.push e, orphans) else
    let parentGone := match e.parent with | some q => evicted.contains q | none => false
    if parentGone then
      (e.idx :: evicted, kept, if subsumesV th tup e.tup then orphans else orphans.push e.tup)
    else if subsumesV th tup e.tup then (e.idx :: evicted, kept, orphans) else (evicted, kept.push e, orphans)

private theorem evictStep_spec (th : Theory y) (tup : Tuple y) (anc : List Nat)
    (s : List Nat × Array (Retained y) × Array (Tuple y)) (e : Retained y) :
    let s' := evictStep th tup anc s e
    (e ∈ s'.2.1.toList ∨ subsumesV th tup e.tup = true ∨ e.tup ∈ s'.2.2.toList) ∧
      (∀ x ∈ s'.2.1.toList, x ∈ s.2.1.toList ∨ x = e) ∧ (∀ x ∈ s.2.1.toList, x ∈ s'.2.1.toList) ∧
      (∀ o ∈ s.2.2.toList, o ∈ s'.2.2.toList) := by
  obtain ⟨evicted, kept, orphans⟩ := s
  simp only [evictStep, Interrupt.guard]
  by_cases hs : subsumesV th tup e.tup = true
  · repeat' split
    all_goals simp_all
  · repeat' split
    all_goals simp_all

private theorem evict_fold (th : Theory y) (tup : Tuple y) (anc : List Nat) :
    ∀ (l : List (Retained y)) (s : List Nat × Array (Retained y) × Array (Tuple y)),
      let s' := l.foldl (evictStep th tup anc) s
      (∀ e ∈ l, e ∈ s'.2.1.toList ∨ subsumesV th tup e.tup = true ∨ e.tup ∈ s'.2.2.toList) ∧
        (∀ x ∈ s'.2.1.toList, x ∈ s.2.1.toList ∨ x ∈ l) ∧ (∀ x ∈ s.2.1.toList, x ∈ s'.2.1.toList) ∧
        (∀ o ∈ s.2.2.toList, o ∈ s'.2.2.toList)
  | [], s => by simp
  | e :: l, s => by
    obtain ⟨here, sub, keep, okeep⟩ := evictStep_spec th tup anc s e
    obtain ⟨rest, sub', keep', okeep'⟩ := evict_fold th tup anc l (evictStep th tup anc s e)
    simp only [List.foldl_cons]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => keep' x (keep x hx), fun o ho => okeep' o (okeep o ho)⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rcases here with h | h | h
        · exact .inl (keep' _ h)
        · exact .inr (.inl h)
        · exact .inr (.inr (okeep' _ h))
      · exact rest x hx
    · rcases sub' x hx with h | h
      · rcases sub x h with h | rfl
        · exact .inl h
        · exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)

/-- An insertion that drops the variant: a retained variant subsumes it. -/
theorem insertVariant_none {th : Theory y} (g : th.Good) {folder : Array (Retained y)} {v : Variant y}
    {idx : Nat} {parent : Option Nat} (h : insertVariant th folder v idx parent = none) :
    CoveredBy (folder.toList.map (·.tup)) v.tuple := by
  unfold insertVariant at h
  dsimp only at h
  split at h
  · next hit =>
    obtain ⟨e, he, hs⟩ := Array.any_eq_true'.mp hit
    exact ⟨e.tup, List.mem_map_of_mem (by simpa using he), subsumesV_sound g hs⟩
  · simp at h

/-- An insertion that keeps the variant: every retained variant stays, or the
new one subsumes it, or it is an orphan; the folder holds the old variants it
keeps and the new one. -/
theorem insertVariant_some {th : Theory y} (g : th.Good) {folder : Array (Retained y)} {v : Variant y}
    {idx : Nat} {parent : Option Nat} {folder' : Array (Retained y)} {orphans : Array (Tuple y)}
    (h : insertVariant th folder v idx parent = some (folder', orphans)) :
    (∀ e ∈ folder.toList, e ∈ folder'.toList ∨ v.tuple.Inst e.tup ∨ e.tup ∈ orphans.toList) ∧
      (∀ x ∈ folder'.toList, x ∈ folder.toList ∨ x = { idx, parent, v, tup := v.tuple }) ∧
      ({ idx, parent, v, tup := v.tuple } : Retained y) ∈ folder'.toList := by
  unfold insertVariant at h
  dsimp only at h
  split at h
  · cases h
  · have fold := evict_fold th v.tuple (ancestors folder (folder.size + 1) parent) folder.toList ([], #[], #[])
    rw [Array.foldl_toList] at fold
    change (match Array.foldl (evictStep th v.tuple (ancestors folder (folder.size + 1) parent)) ([], #[], #[])
        folder with
      | (_, kept, orphans) => some (kept.push { idx, parent, v, tup := v.tuple }, orphans)) = _ at h
    generalize Array.foldl (evictStep th v.tuple (ancestors folder (folder.size + 1) parent)) ([], #[], #[])
      folder = res at h fold
    obtain ⟨_, kept, orph⟩ := res
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨cov, sub, _, _⟩ := fold
    refine ⟨fun e he => ?_, fun x hx => ?_, by simp⟩
    · rcases cov e he with h | h | h
      · exact .inl (by simp [h])
      · exact .inr (.inl (subsumesV_sound g h))
      · exact .inr (.inr h)
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rcases sub x hx with h | h
        · simp at h
        · exact .inl h
      · exact .inr rfl

/-! ### The invariant of the search -/

/-- The invariant of the search: `seen` holds every variant offered so far,
`out` every variant listed so far, `pend` the children of the variant being
narrowed that are still to be offered; `Ok` holds of the memo. -/
structure Inv (th : Theory y) (fuel : Nat) (Ok : UCache y → Prop) (st : SearchSt y)
    (seen out pend : List (Variant y)) : Prop where
  covered : ∀ c ∈ seen, CoveredBy (st.folder.toList.map (·.tup) ++ st.orphans.toList) c.tuple
  tup : ∀ e ∈ st.folder.toList, e.tup = e.v.tuple
  inseen : ∀ e ∈ st.folder.toList, e.v ∈ seen
  expanded : ∀ e ∈ st.folder.toList, e.expanded = true →
    ∃ c kids c', Ok c ∧ narrow th fuel c e.v = some (kids, c') ∧ ∀ k ∈ kids.toList, k ∈ seen ∨ k ∈ pend
  listed : ∀ e ∈ st.folder.toList, e.listed = true → e.v ∈ out
  outseen : ∀ v ∈ out, v ∈ seen
  cache : Ok st.cache

omit [Interrupt] in
theorem mem_modify {α : Type} {a : Array α} {p : Nat} {f : α → α} {x : α} (hx : x ∈ (a.modify p f).toList) :
    x ∈ a.toList ∨ ∃ h : p < a.size, x = f a[p] := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < (a.modify p f).size := by simpa using hj
  rw [Array.getElem_toList, Array.getElem_modify hj']
  split
  · next e => subst e; exact .inr ⟨by simpa using hj, rfl⟩
  · exact .inl (Array.getElem_mem_toList _)

/-- One step of `offerKids`. -/
def offerOne (th : Theory y) (i : Nat) (st : SearchSt y) (kv : Variant y) : SearchSt y :=
  match insertVariant th st.folder kv st.next (some i) with
  | some (f, orphans) =>
    { st with next := st.next + 1, folder := f, frontier := st.frontier.push st.next,
              orphans := if orphans.isEmpty then st.orphans else st.orphans ++ orphans }
  | none => { st with next := st.next + 1 }

theorem offerKids_eq (th : Theory y) (i : Nat) (kids : List (Variant y)) (st : SearchSt y) :
    offerKids th i kids st = kids.foldl (offerOne th i) st := rfl

theorem offerOne_inv {th : Theory y} (g : th.Good) {fuel : Nat} {Ok : UCache y → Prop} (i : Nat)
    {st : SearchSt y} {seen out rest : List (Variant y)} {kv : Variant y}
    (inv : Inv th fuel Ok st seen out (kv :: rest)) :
    Inv th fuel Ok (offerOne th i st kv) (seen ++ [kv]) out rest ∧ (offerOne th i st kv).cache = st.cache := by
  have pendOk (k) (hk : k ∈ seen ∨ k ∈ kv :: rest) : k ∈ seen ++ [kv] ∨ k ∈ rest := by
    rcases hk with hk | hk
    · exact .inl (List.mem_append_left _ hk)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
      · exact .inr hk
  unfold offerOne
  split
  · next f orph hins =>
    obtain ⟨keep, sub, newIn⟩ := insertVariant_some g hins
    have orphOld (o) (ho : o ∈ st.orphans.toList) :
        o ∈ (if orph.isEmpty then st.orphans else st.orphans ++ orph).toList := by
      split <;> simp [ho]
    have orphNew (o) (ho : o ∈ orph.toList) :
        o ∈ (if orph.isEmpty then st.orphans else st.orphans ++ orph).toList := by
      split
      · next he => simp [Array.isEmpty_iff] at he; subst he; simp at ho
      · simp [ho]
    refine ⟨⟨fun c hc => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hexp => ?_, fun x hx hl => ?_,
      fun v hv => List.mem_append_left _ (inv.outseen v hv), inv.cache⟩, rfl⟩
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨t, ht, inst⟩ := inv.covered c hc
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
          rcases keep e he with h | h | h
          · exact ⟨e.tup, List.mem_append_left _ (List.mem_map_of_mem h), inst⟩
          · exact ⟨kv.tuple, List.mem_append_left _ (List.mem_map_of_mem newIn), h.trans inst⟩
          · exact ⟨e.tup, List.mem_append_right _ (orphNew _ h), inst⟩
        · exact ⟨t, List.mem_append_right _ (orphOld _ ht), inst⟩
      · rw [List.mem_singleton.mp hc]
        exact ⟨kv.tuple, List.mem_append_left _ (List.mem_map_of_mem newIn), Tuple.Inst.refl _⟩
    · rcases sub x hx with h | rfl
      · exact inv.tup x h
      · rfl
    · rcases sub x hx with h | rfl
      · exact List.mem_append_left _ (inv.inseen x h)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rcases sub x hx with h | rfl
      · obtain ⟨c, ks, c', ok, hn, hk⟩ := inv.expanded x h hexp
        exact ⟨c, ks, c', ok, hn, fun k hk' => pendOk k (hk k hk')⟩
      · cases hexp
    · rcases sub x hx with h | rfl
      · exact inv.listed x h hl
      · cases hl
  · next hins =>
    have cov := insertVariant_none g hins
    refine ⟨⟨fun c hc => ?_, inv.tup, fun x hx => List.mem_append_left _ (inv.inseen x hx),
      fun x hx hexp => ?_, inv.listed, fun v hv => List.mem_append_left _ (inv.outseen v hv), inv.cache⟩, rfl⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact inv.covered c hc
      · rw [List.mem_singleton.mp hc]
        obtain ⟨t, ht, inst⟩ := cov
        exact ⟨t, List.mem_append_left _ ht, inst⟩
    · obtain ⟨c, ks, c', ok, hn, hk⟩ := inv.expanded x hx hexp
      exact ⟨c, ks, c', ok, hn, fun k hk' => pendOk k (hk k hk')⟩

theorem offerKids_inv {th : Theory y} (g : th.Good) {fuel : Nat} {Ok : UCache y → Prop} (i : Nat) :
    ∀ (kids : List (Variant y)) (st : SearchSt y) (seen out : List (Variant y)),
      Inv th fuel Ok st seen out kids →
        Inv th fuel Ok (offerKids th i kids st) (seen ++ kids) out [] ∧ (offerKids th i kids st).cache = st.cache
  | [], st, seen, out, inv => by simpa [offerKids] using inv
  | kv :: kids, st, seen, out, inv => by
    have step := offerOne_inv g i inv
    obtain ⟨rest, cache⟩ := offerKids_inv g i kids _ (seen ++ [kv]) out step.1
    rw [offerKids_eq] at rest cache ⊢
    rw [List.foldl_cons]
    exact ⟨by simpa [List.append_assoc] using rest, cache.trans step.2⟩

/-- Narrowing a retained variant marks it, with the children still to offer. -/
theorem expandOne_inv {th : Theory y} {fuel : Nat} {Ok : UCache y → Prop}
    (pres : ∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c')
    {st : SearchSt y} {seen out : List (Variant y)} (inv : Inv th fuel Ok st seen out []) {p : Nat} {r : Retained y}
    (hr : st.folder[p]? = some r) {kids : Array (Variant y)} {cache : UCache y}
    (hn : narrow th fuel st.cache r.v = some (kids, cache)) :
    Inv th fuel Ok { st with cache, folder := st.folder.modify p fun e => { e with expanded := true } }
      seen out kids.toList := by
  have hp : p < st.folder.size := by
    rcases Nat.lt_or_ge p st.folder.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hr; cases hr
  have hrp : st.folder[p] = r := by
    rw [Array.getElem?_eq_getElem hp] at hr; exact Option.some.inj hr
  have tups : (st.folder.modify p fun e => { e with expanded := true }).toList.map (·.tup) =
      st.folder.toList.map (·.tup) := by
    rw [Array.toList_modify]
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_modify]
      split <;> rfl
  refine ⟨fun c hc => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hexp => ?_, fun x hx hl => ?_,
    inv.outseen, pres _ _ _ _ inv.cache hn⟩
  · simp only
    rw [tups]
    exact inv.covered c hc
  · rcases mem_modify hx with h | ⟨hp', rfl⟩
    · exact inv.tup x h
    · exact inv.tup (st.folder[p]'hp') (Array.getElem_mem_toList _)
  · rcases mem_modify hx with h | ⟨hp', rfl⟩
    · exact inv.inseen x h
    · exact inv.inseen (st.folder[p]'hp') (Array.getElem_mem_toList _)
  · rcases mem_modify hx with h | ⟨hp', rfl⟩
    · obtain ⟨c, ks, c', ok, hn', hk⟩ := inv.expanded x h hexp
      exact ⟨c, ks, c', ok, hn', fun k hk' => .inl ((hk k hk').elim id (fun h => by simp at h))⟩
    · refine ⟨st.cache, kids, cache, inv.cache, ?_, fun k hk => .inr hk⟩
      show narrow th fuel st.cache (st.folder[p]'hp').v = _
      rw [hrp]
      exact hn
  · rcases mem_modify hx with h | ⟨hp', rfl⟩
    · exact inv.listed x h hl
    · exact inv.listed (st.folder[p]'hp') (Array.getElem_mem_toList _) hl

theorem expandLayer_inv {th : Theory y} (g : th.Good) {fuel : Nat} {Ok : UCache y → Prop}
    (pres : ∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') {out : List (Variant y)} :
    ∀ (frontier : List Nat) (st st' : SearchSt y) (seen : List (Variant y)), Inv th fuel Ok st seen out [] →
      expandLayer th fuel frontier st = some st' →
        ∃ seen', (∀ v ∈ seen, v ∈ seen') ∧ Inv th fuel Ok st' seen' out []
  | [], st, st', seen, inv, h => by
    simp only [expandLayer, List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨seen, fun _ h => h, inv⟩
  | i :: frontier, st, st', seen, inv, h => by
    unfold expandLayer at h
    rw [List.foldlM_cons] at h
    obtain ⟨st1, h1, hrest⟩ := Option.bind_eq_some_iff.mp h
    have one : ∃ seen1, (∀ v ∈ seen, v ∈ seen1) ∧ Inv th fuel Ok st1 seen1 out [] := by
      simp only [Interrupt.guard] at h1
      split at h1
      · cases h1; exact ⟨seen, fun _ h => h, inv⟩
      · split at h1
        · cases h1; exact ⟨seen, fun _ h => h, inv⟩
        · next p _ r hr =>
          obtain ⟨⟨kids, cache⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp h1
          have mid := expandOne_inv pres inv hr hn
          exact ⟨seen ++ kids.toList, fun v hv => List.mem_append_left _ hv,
            (offerKids_inv g i kids.toList _ seen out mid).1⟩
    obtain ⟨seen1, sub1, inv1⟩ := one
    obtain ⟨seen2, sub2, inv2⟩ := expandLayer_inv g pres frontier st1 st' seen1 inv1 hrest
    exact ⟨seen2, fun v hv => sub2 v (sub1 v hv), inv2⟩

theorem layersFrom_inv {th : Theory y} (g : th.Good) {fuel : Nat} {Ok : UCache y → Prop}
    (pres : ∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') :
    ∀ (n last : Nat) (st : SearchSt y) (out : Array (Variant y)) (seen : List (Variant y))
      (out' : Array (Variant y)) (st' : SearchSt y), Inv th fuel Ok st seen out.toList [] →
      layersFrom th fuel n last st out = some (out', st') →
        ∃ seen', (∀ v ∈ seen, v ∈ seen') ∧ Inv th fuel Ok st' seen' out'.toList []
  | 0, _, _, _, _, _, _, _, h => by simp [layersFrom] at h
  | n + 1, last, st, out, seen, out', st', inv, h => by
    unfold layersFrom at h
    split at h
    · cases h; exact ⟨seen, fun _ h => h, inv⟩
    · simp only [Interrupt.guard] at h
      obtain ⟨st1, h1, hrest⟩ := Option.bind_eq_some_iff.mp h
      have inv0 : Inv th fuel Ok { st with frontier := #[] } seen out.toList [] :=
        ⟨inv.covered, inv.tup, inv.inseen, inv.expanded, inv.listed, inv.outseen, inv.cache⟩
      obtain ⟨seen1, sub1, inv1⟩ := expandLayer_inv g pres _ _ _ seen inv0 h1
      split at hrest
      · cases hrest; exact ⟨seen1, sub1, inv1⟩
      · let listed := st1.folder.filter (·.idx > last)
        let st2 : SearchSt y :=
          { st1 with folder := st1.folder.map fun e => if e.idx > last then { e with listed := true } else e }
        have inv2 : Inv th fuel Ok st2 seen1 (out ++ listed.map (·.v)).toList [] := by
          have mem (x) (hx : x ∈ st2.folder.toList) : ∃ e ∈ st1.folder.toList,
              x = if last < e.idx then { e with listed := true } else e := by
            simp only [st2, Array.toList_map, List.mem_map] at hx
            obtain ⟨e, he, rfl⟩ := hx
            exact ⟨e, he, rfl⟩
          have tups : st2.folder.toList.map (·.tup) = st1.folder.toList.map (·.tup) := by
            simp only [st2, Array.toList_map, List.map_map]
            apply List.map_congr_left
            intro e _
            simp only [Function.comp]
            split <;> rfl
          refine ⟨fun c hc => by rw [tups]; exact inv1.covered c hc, fun x hx => ?_, fun x hx => ?_,
            fun x hx hexp => ?_, fun x hx hl => ?_, fun v hv => ?_, inv1.cache⟩
          · obtain ⟨e, he, rfl⟩ := mem x hx
            by_cases gt : last < e.idx <;> simp only [gt, ite_true, ite_false] <;> exact inv1.tup e he
          · obtain ⟨e, he, rfl⟩ := mem x hx
            by_cases gt : last < e.idx <;> simp only [gt, ite_true, ite_false] <;> exact inv1.inseen e he
          · obtain ⟨e, he, rfl⟩ := mem x hx
            by_cases gt : last < e.idx <;> simp only [gt, ite_true, ite_false] at hexp ⊢ <;>
              exact inv1.expanded e he hexp
          · obtain ⟨e, he, rfl⟩ := mem x hx
            by_cases gt : last < e.idx
            · simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map, gt, ite_true]
              exact .inr ⟨e, by simpa [listed] using ⟨(by simpa using he : e ∈ st1.folder), gt⟩, rfl⟩
            · simp only [gt, ite_false] at hl
              simp only [Array.toList_append, List.mem_append, gt, ite_false]
              exact .inl (inv1.listed e he hl)
          · simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at hv
            rcases hv with hv | ⟨e, he, rfl⟩
            · exact inv1.outseen v hv
            · exact inv1.inseen e (by simp [listed] at he; simpa using he.1)
        obtain ⟨seen2, sub2, inv3⟩ := layersFrom_inv g pres n _ st2 _ seen1 out' st' inv2 hrest
        exact ⟨seen2, fun v hv => sub2 v (sub1 v hv), inv3⟩

/-- What the search establishes, once its checks after the search passed:
every variant it ever offered, the root among them and every listed variant
too, is an instance of a retained variant that was listed and narrowed, whose
children were all offered. -/
theorem search_spec {th : Theory y} (g : th.Good) {fuel layers : Nat} {Ok : UCache y → Prop} (empty : Ok {})
    (pres : ∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c')
    {qsorts : Array SortId} {qnames : Array Nat} {query : D y} {out : Array (Variant y)} {order : Array Nat}
    {st : SearchSt y} (h : search th fuel layers qsorts qnames query = some (out, order, st))
    (narrowed : (st.folder.all fun e => e.expanded && e.listed) = true)
    (orphans : (st.orphans.all fun o => st.folder.any fun e => e.tup.subsumesChecked th.vr o) = true) :
    ∃ (r : Variant y) (seen : List (Variant y)), root th fuel qsorts qnames query = some (r, order) ∧ r ∈ seen ∧ (∀ v ∈ out.toList, v ∈ seen) ∧
      ∀ c ∈ seen, ∃ e ∈ st.folder.toList, e.v ∈ out.toList ∧ e.v.tuple.Inst (Variant.tuple c) ∧
        ∃ cache kids cache', Ok cache ∧ narrow th fuel cache e.v = some (kids, cache') ∧
          ∀ k ∈ kids.toList, k ∈ seen := by
  unfold search at h
  obtain ⟨⟨r, order'⟩, hroot, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨out1, st1⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  let st0 : SearchSt y :=
    { folder := #[{ idx := 0, parent := none, v := r, tup := r.tuple, listed := true }], frontier := #[0],
      next := 1, cache := {} }
  have inv0 : Inv th fuel Ok st0 [r] #[r].toList [] := by
    refine ⟨fun c hc => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hexp => ?_, fun x hx _ => ?_,
      fun v hv => hv, empty⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨r.tuple, by simp [st0], Tuple.Inst.refl _⟩
    · simp [st0] at hx; subst hx; rfl
    · simp [st0] at hx; subst hx; simp
    · simp [st0] at hx; subst hx; cases hexp
    · simp [st0] at hx; subst hx; simp
  obtain ⟨seen, sub, inv⟩ := layersFrom_inv g pres _ _ st0 _ [r] out1 st1 inv0 hl
  refine ⟨r, seen, hroot, sub r (List.mem_singleton_self _), inv.outseen, fun c hc => ?_⟩
  have final (e) (he : e ∈ st1.folder.toList) := Array.all_eq_true'.mp narrowed e (by simpa using he)
  obtain ⟨t, ht, inst⟩ := inv.covered c hc
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have both := final e he
    simp only [Bool.and_eq_true] at both
    obtain ⟨cache, kids, cache', ok, hn, hk⟩ := inv.expanded e he both.1
    refine ⟨e, he, inv.listed e he both.2, inv.tup e he ▸ inst, cache, kids, cache', ok, hn,
      fun k hk' => (hk k hk').elim id (fun h => by simp at h)⟩
  · obtain ⟨e, he, hs⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp orphans t (by simpa using ht))
    have he' : e ∈ st1.folder.toList := by simpa using he
    have both := final e he'
    simp only [Bool.and_eq_true] at both
    obtain ⟨cache, kids, cache', ok, hn, hk⟩ := inv.expanded e he' both.1
    refine ⟨e, he', inv.listed e he' both.2,
      inv.tup e he' ▸ (Tuple.subsumesChecked_sound g.sorted hs).trans inst, cache, kids, cache', ok, hn,
      fun k hk' => (hk k hk').elim id (fun h => by simp at h)⟩

end TamarinAlgebra.MaudeVariants
