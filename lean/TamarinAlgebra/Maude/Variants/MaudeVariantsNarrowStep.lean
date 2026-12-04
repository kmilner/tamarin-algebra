import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowUnify

/-!
# The filter of a narrowing step

The cache of canonical answers stays sound and complete (`CacheOk`); the
filter keeps, for every unifier offered to it, one whose bindings of the
term's variables have those of the offered one as an instance; every unifier
in the filter comes from a position, an equation and a sound answer.
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-- The invariant of the cache of a search: a sound memo, and the answers of
every canonical problem complete, the kept ones sound. -/
def CacheOk (th : Theory y) (c : UCache y) : Prop :=
  MemoOk th c.reducibles ∧ ∀ (key : CKey y) (answers : Array (CAnswer y)), c.answers[key]? = some answers →
    ∀ e ∈ th.eqs, e.idx = key.eq → key.node.Wf → (∀ j ∈ key.node.vars, j < key.sorts.size) →
      CSpec th e key.node key.sorts answers

theorem cacheOk_empty (th : Theory y) : CacheOk th {} :=
  ⟨memoOk_empty th, fun key answers h => by simp at h⟩

/-- A unifier of a later filter covers `u`. -/
def Covered (filter : Array (Unifier y)) (u : Unifier y) : Prop :=
  ∃ w ∈ filter.toList, w.tup.Inst u.tup

theorem subsumes_sound {th : Theory y} (g : th.Good) {a b : Unifier y} (h : a.subsumes th b = true) :
    a.tup.Inst b.tup := by
  unfold Unifier.subsumes at h
  simp only [g.checked, ↓reduceIte] at h
  exact Tuple.subsumesChecked_sound g.sorted h

theorem offer_mem {th : Theory y} {F : Array (Unifier y)} {u w : Unifier y} (h : w ∈ (offer th F u).toList) :
    w ∈ F.toList ∨ w = u := by
  unfold offer at h
  split at h
  · exact .inl h
  · split at h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton, Array.toList_filter, List.mem_filter] at h
      rcases h with h | h
      · exact .inl h.1
      · exact .inr h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      exact h

theorem offer_self {th : Theory y} (g : th.Good) (F : Array (Unifier y)) (u : Unifier y) :
    Covered (offer th F u) u := by
  unfold offer
  split
  · next h =>
    obtain ⟨i, hi, hs⟩ := Array.any_eq_true.mp h
    exact ⟨F[i], Array.getElem_mem_toList hi, subsumes_sound g hs⟩
  · split
    · exact ⟨u, by simp, Tuple.Inst.refl _⟩
    · exact ⟨u, by simp, Tuple.Inst.refl _⟩

theorem offer_keep {th : Theory y} (g : th.Good) {F : Array (Unifier y)} (u : Unifier y) {v : Unifier y}
    (h : Covered F v) : Covered (offer th F u) v := by
  obtain ⟨w, hw, inst⟩ := h
  unfold offer
  split
  · exact ⟨w, hw, inst⟩
  · split
    · by_cases ev : u.subsumes th w = true
      · exact ⟨u, by simp, (subsumes_sound g ev).trans inst⟩
      · refine ⟨w, ?_, inst⟩
        simp only [Array.toList_push, List.mem_append, Array.toList_filter, List.mem_filter]
        exact .inl ⟨hw, by simpa using ev⟩
    · exact ⟨w, by simp [hw], inst⟩

/-- The unifier that an answer of the canonical problem of `e` at `site` gives. -/
def Site.unifier (site : Site y) (e : Eqn y) (a : CAnswer y) : Unifier y :=
  { ans := a, cs := site.cs, ne := e.sorts.size, path := site.path, rhs := e.rhs, tup := Tuple.embed site.em a.tup }

theorem fold_offer {th : Theory y} (g : th.Good) (site : Site y) (e : Eqn y) :
    ∀ (answers : List (CAnswer y)) (F : Array (Unifier y)),
      let F' := answers.foldl (fun filter a => Interrupt.guard filter fun _ =>
        if a.dropped then filter else offer th filter (site.unifier e a)) F
      (∀ w ∈ F'.toList, w ∈ F.toList ∨ ∃ a ∈ answers, a.dropped = false ∧ w = site.unifier e a) ∧
      (∀ v, Covered F v → Covered F' v) ∧
      (∀ a ∈ answers, a.dropped = false → Covered F' (site.unifier e a))
  | [], F => ⟨fun w h => .inl h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | a :: as, F => by
    obtain ⟨m1, c1, s1⟩ := fold_offer g site e as (if a.dropped then F else offer th F (site.unifier e a))
    simp only [List.foldl_cons, Interrupt.guard] at m1 c1 s1 ⊢
    refine ⟨fun w hw => ?_, fun v hv => c1 v ?_, fun b hb hd => ?_⟩
    · rcases m1 w hw with h | ⟨b, hb, hd, rfl⟩
      · split at h
        · exact .inl h
        · rcases offer_mem h with h | rfl
          · exact .inl h
          · next hd => exact .inr ⟨a, List.mem_cons_self, by simpa using hd, rfl⟩
      · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hd, rfl⟩
    · split
      · exact hv
      · exact offer_keep g _ hv
    · rcases List.mem_cons.mp hb with rfl | hb
      · apply c1
        rw [hd]
        exact offer_self g F _
      · exact s1 b hb hd

/-- The filter after the answers of `e` at `site`. -/
def offerAll (th : Theory y) (site : Site y) (e : Eqn y) (answers : Array (CAnswer y)) (F : Array (Unifier y)) :
    Array (Unifier y) :=
  answers.toList.foldl (fun filter a => Interrupt.guard filter fun _ =>
    if a.dropped then filter else offer th filter (site.unifier e a)) F

theorem offerAt_spec {th : Theory y} (g : th.Good)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {fuel : Nat} {site : Site y} {e : Eqn y}
    (he : e ∈ th.eqs) {st st' : Step y} (hc : CacheOk th st.cache) (h : offerAt th fuel site e st = some st') :
    CacheOk th st'.cache ∧ ∃ answers : Array (CAnswer y),
      (site.node.Wf → (∀ j ∈ site.node.vars, j < site.csorts.size) → CSpec th e site.node site.csorts answers) ∧
      st'.filter = offerAll th site e answers st.filter := by
  unfold offerAt at h
  dsimp only at h
  split at h
  · next answers hget =>
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨hc, answers, fun wf fit => hc.2 _ answers (by rw [← Std.HashMap.get?_eq_getElem?]; exact hget) e he rfl wf fit, ?_⟩
    simp only [offerAll, ← Array.foldl_toList]
    rfl
  · next hget =>
    obtain ⟨⟨answers1, cache'⟩, hfound, he'⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨answers, memo'⟩, hcan, hf⟩ := Option.map_eq_some_iff.mp hfound
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    subst he'
    refine ⟨⟨canonical_memo g hc.1 hcan, fun key ans hk e' he'' hidx wf fit => ?_⟩, answers,
      fun wf fit => (canonical_spec g he (fits e he) wf fit hc.1 hcan).2, ?_⟩
    · simp only at hk
      rw [Std.HashMap.getElem?_insert] at hk
      split at hk
      · next hkey =>
        have hkey := eq_of_beq hkey
        subst hkey
        simp only [Option.some.injEq] at hk
        subst hk
        have : e' = e := inj e' he'' e he hidx
        subst this
        exact (canonical_spec g he (fits e' he) wf fit hc.1 hcan).2
      · exact hc.2 key ans hk e' he'' hidx wf fit
    · simp only [offerAll, ← Array.foldl_toList]
      rfl

theorem At.wf {t d : D y} {p : List Nat} (h : At t p d) (wf : t.Wf) : d.Wf := by
  induction h with
  | here => exact wf
  | free hj _ ih => simp only [Dag.Wf] at wf; exact ih (wf.2 _ (List.mem_of_getElem? hj))
  | left _ ih => simp only [Dag.Wf] at wf; exact ih wf.1
  | right _ ih => simp only [Dag.Wf] at wf; exact ih wf.2
  | ac hj _ ih => simp only [Dag.Wf] at wf; exact ih (wf.2 _ (mem_of_runsOf (List.mem_of_getElem? hj)))

theorem At.vars_sub {t d : D y} {p : List Nat} (h : At t p d) : ∀ x ∈ d.vars, x ∈ t.vars := by
  induction h with
  | here => exact fun x hx => hx
  | free hj _ ih =>
    intro x hx; rw [Dag.vars_free]; exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hj, ih x hx⟩
  | left _ ih => intro x hx; simp [Dag.vars, ih x hx]
  | right _ ih => intro x hx; simp [Dag.vars, ih x hx]
  | ac hj _ ih =>
    intro x hx; rw [Dag.vars_ac]
    exact List.mem_flatMap.mpr ⟨_, mem_of_runsOf (List.mem_of_getElem? hj), ih x hx⟩

theorem SiteOk.node_wf {fr : Frame y} {path : List Nat} {node : D y} {site : Site y} (so : SiteOk fr path node site)
    (wf : node.Wf) : site.node.Wf := by
  obtain ⟨σ, he, -⟩ := so.slot
  rw [he]; exact rename_wf σ node wf

theorem SiteOk.node_fit {fr : Frame y} {path : List Nat} {node : D y} {site : Site y} (so : SiteOk fr path node site) :
    ∀ j ∈ site.node.vars, j < site.csorts.size := by
  obtain ⟨σ, he, hσ⟩ := so.slot
  intro j hj
  rw [he] at hj
  obtain ⟨x, hx, rfl⟩ := (mem_vars_rename σ node j).mp hj
  rw [so.csorts, Array.size_map]
  exact (hσ x hx).1

/-- A unifier of the filter: the unifier of a sound answer of the canonical
problem of an equation at a position of the term. -/
def UGood (th : Theory y) (fr : Frame y) (u : Unifier y) : Prop :=
  ∃ path node e, At fr.v.term path node ∧ e ∈ th.eqs ∧ SiteOk fr path node (Site.of fr path node) ∧
    CSound e (Site.of fr path node).node (Site.of fr path node).csorts u.ans ∧
    u = (Site.of fr path node).unifier e u.ans

theorem foldl_bind_none {α β : Type} (f : β → α → Option β) :
    ∀ l : List α, l.foldl (fun acc a => acc.bind fun b => f b a) none = none
  | [] => rfl
  | _ :: l => foldl_bind_none f l

theorem eqs_fold_spec {th : Theory y} (g : th.Good)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {fuel : Nat} {site : Site y} :
    ∀ (es : List (Eqn y)), (∀ e ∈ es, e ∈ th.eqs) → ∀ (st st' : Step y), CacheOk th st.cache →
      es.foldl (fun acc e => acc.bind fun st => Interrupt.guard none fun _ => offerAt th fuel site e st) (some st) =
        some st' →
      CacheOk th st'.cache ∧ (∀ v, Covered st.filter v → Covered st'.filter v) ∧
      (∀ w ∈ st'.filter.toList, w ∈ st.filter.toList ∨ ∃ e ∈ es, ∃ answers : Array (CAnswer y),
        (site.node.Wf → (∀ j ∈ site.node.vars, j < site.csorts.size) → CSpec th e site.node site.csorts answers) ∧
        ∃ a ∈ answers.toList, a.dropped = false ∧ w = site.unifier e a) ∧
      (∀ e ∈ es, ∃ answers : Array (CAnswer y),
        (site.node.Wf → (∀ j ∈ site.node.vars, j < site.csorts.size) → CSpec th e site.node site.csorts answers) ∧
        ∀ a ∈ answers.toList, a.dropped = false → Covered st'.filter (site.unifier e a))
  | [], _, st, st', hc, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨hc, fun _ h => h, fun w hw => .inl hw, fun e he => absurd he List.not_mem_nil⟩
  | e :: es, hes, st, st', hc, h => by
    simp only [List.foldl_cons, Option.bind_some, Interrupt.guard] at h
    cases h1 : offerAt th fuel site e st with
    | none => rw [h1, foldl_bind_none] at h; cases h
    | some st1 =>
      rw [h1] at h
      have he := hes e List.mem_cons_self
      obtain ⟨c1, answers, spec, hf⟩ := offerAt_spec g inj fits he hc h1
      obtain ⟨m0, cov0, all0⟩ := fold_offer g site e answers.toList st.filter
      rw [← offerAll, ← hf] at m0 cov0 all0
      obtain ⟨c2, cov, mem, all⟩ := eqs_fold_spec g inj fits es (fun e he => hes e (List.mem_cons_of_mem _ he))
        st1 st' c1 h
      refine ⟨c2, fun v hv => cov v (cov0 v hv), fun w hw => ?_, fun e' he' => ?_⟩
      · rcases mem w hw with hw | ⟨e', he', ans, sp, a, ha, hd, rfl⟩
        · rcases m0 w hw with hw | ⟨a, ha, hd, rfl⟩
          · exact .inl hw
          · exact .inr ⟨e, List.mem_cons_self, answers, spec, a, ha, hd, rfl⟩
        · exact .inr ⟨e', List.mem_cons_of_mem _ he', ans, sp, a, ha, hd, rfl⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨answers, spec, fun a ha hd => cov _ (all0 a ha hd)⟩
        · exact all e' he'

theorem collect_spec {th : Theory y} (g : th.Good)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {fuel : Nat} {fr : Frame y} (fo : FrameOk fr)
    (wf : fr.v.term.Wf) :
    ∀ (ps : List (List Nat × D y)) (st st' : Step y), (∀ x ∈ ps, At fr.v.term x.1.reverse x.2) →
      CacheOk th st.cache → collect th fuel fr ps st = some st' →
      CacheOk th st'.cache ∧ (∀ v, Covered st.filter v → Covered st'.filter v) ∧
      (∀ w ∈ st'.filter.toList, w ∈ st.filter.toList ∨ UGood th fr w) ∧
      (∀ x ∈ ps, ∀ e ∈ th.at (topKey x.2), ∃ answers : Array (CAnswer y),
        CSpec th e (Site.of fr x.1.reverse x.2).node (Site.of fr x.1.reverse x.2).csorts answers ∧
        SiteOk fr x.1.reverse x.2 (Site.of fr x.1.reverse x.2) ∧
        ∀ a ∈ answers.toList, a.dropped = false → Covered st'.filter ((Site.of fr x.1.reverse x.2).unifier e a))
  | [], st, st', _, hc, h => by
    simp only [collect, Option.some.injEq] at h
    subst h
    exact ⟨hc, fun _ h => h, fun w hw => .inl hw, fun x hx => absurd hx List.not_mem_nil⟩
  | (path, node) :: rest, st, st', hat, hc, h => by
    have hat0 := hat _ List.mem_cons_self
    have hatr : ∀ x ∈ rest, At fr.v.term x.1.reverse x.2 := fun x hx => hat x (List.mem_cons_of_mem _ hx)
    unfold collect at h
    dsimp only at h
    split at h
    · next hempty =>
      obtain ⟨c, cov, mem, all⟩ := collect_spec g inj fits fo wf rest st st' hatr hc h
      refine ⟨c, cov, mem, fun x hx e he => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [Array.isEmpty_iff] at hempty
        simp [hempty] at he
      · exact all x hx e he
    · split at h
      · cases h
      · next hcov =>
        have cov : (Site.of fr path.reverse node).covers node = true := by
          simpa [g.checked] using hcov
        have so := Site.of_ok fo (fun x hx => hat0.vars_sub x hx) cov
        have swf := so.node_wf (hat0.wf wf)
        have sfit := so.node_fit
        obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [← Array.foldl_toList] at h1
        obtain ⟨c1, cov1, mem1, all1⟩ := eqs_fold_spec g inj fits (site := Site.of fr path.reverse node)
          (th.at (topKey node)).toList (fun e he => g.at_mem _ e (by simpa using he)) st st1 hc h1
        obtain ⟨c2, cov2, mem2, all2⟩ := collect_spec g inj fits fo wf rest st1 st' hatr c1 h2
        refine ⟨c2, fun v hv => cov2 v (cov1 v hv), fun w hw => ?_, fun x hx e he => ?_⟩
        · rcases mem2 w hw with hw | hw
          · rcases mem1 w hw with hw | ⟨e, he, answers, sp, a, ha, hd, rfl⟩
            · exact .inl hw
            · exact .inr ⟨path.reverse, node, e, hat0, g.at_mem _ e (by simpa using he), so,
                (sp swf sfit).2 a ha hd, rfl⟩
          · exact .inr hw
        · rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨answers, sp, cv⟩ := all1 e (by simpa using he)
            exact ⟨answers, sp swf sfit, so, fun a ha hd => cov2 _ (cv a ha hd)⟩
          · exact all2 x hx e he

end TamarinAlgebra.MaudeVariants
