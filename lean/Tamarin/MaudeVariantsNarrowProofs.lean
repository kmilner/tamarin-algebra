import Tamarin.MaudeVariantsNarrowLift

/-!
# One narrowing step finds a step for every reducible instance

The child of a unifier of the filter whose bindings of the term's variables
have an instance's as an instance follows a rewrite step of that instance
(`child_spec`); a reducible instance of a variant whose bindings are normal
offers such a unifier (`narrow_descent`); the children are checked
(`Variant.ok`). Together: `narrow_spec'`, the statement of
`TheoryMaudeVariants.narrow_spec` over copies of its predicates.
-/
namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

theorem normal_fold {R : Root (Sig y)} {f : (Sig y).ACSym} :
    ∀ {t : Term (Sig y)} {ts : List (Term (Sig y))}, Normal R (ACRepresentation.fold f t ts) →
      ∀ u ∈ t :: ts, Normal R u
  | t, [], h, u, hu => by simp only [List.mem_singleton] at hu; subst hu; exact h
  | t, v :: vs, h, u, hu => by
    simp only [ACRepresentation.fold] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (normal_ac_children f h).1
    · exact normal_fold (normal_ac_children f h).2 u hu

theorem normal_var {R : Root (Sig y)} {δ : Nat → Term (Sig y)} :
    ∀ (d : D y), d.Wf → ∀ {j : Nat}, j ∈ d.vars → Normal R (Dag.eval δ d) → Normal R (δ j) := by
  intro d
  induction d using Dag.induct' with
  | var i => intro _ j hj hn; simp only [Dag.vars, List.mem_singleton] at hj; subst hj; simpa [Dag.eval_var] using hn
  | atom => intro _ j hj; simp [Dag.vars] at hj
  | free f args ih =>
    intro wf j hj hn
    simp only [Dag.Wf] at wf
    rw [Dag.vars_free] at hj
    obtain ⟨d, hd, hjd⟩ := List.mem_flatMap.mp hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [Dag.eval_free] at hn
    have child := normal_free_child f _ hn ⟨i, by
      show i < (y.free.getD f (#[], .msg)).1.size
      rw [← wf.1]; exact hi⟩
    simp only [Dag.getD_map_eval δ args i hi] at child
    exact ih _ hd (wf.2 _ hd) hjd child
  | comm f a b ia ib =>
    intro wf j hj hn
    simp only [Dag.Wf] at wf
    rw [Dag.eval_comm] at hn
    simp only [Dag.vars, List.mem_append] at hj
    rcases hj with hj | hj
    · exact ia wf.1 hj (normal_comm_children f hn).1
    · exact ib wf.2 hj (normal_comm_children f hn).2
  | ac f args ih =>
    intro wf j hj hn
    simp only [Dag.Wf] at wf
    rw [Dag.vars_ac] at hj
    obtain ⟨d, hd, hjd⟩ := List.mem_flatMap.mp hj
    rw [Dag.eval_ac] at hn
    obtain ⟨a0, rest, hargs⟩ := List.exists_cons_of_ne_nil (show args ≠ [] by intro h; simp [h] at wf)
    rw [hargs, List.map_cons] at hn
    exact ih d hd (wf.2 d hd) hjd (normal_fold hn _ (by rw [← List.map_cons, ← hargs]; exact List.mem_map_of_mem hd))

/-- The checks of a new variant give what narrowing asks of it. -/
theorem Variant.ok_spec {v : Variant y} (h : v.ok = true) :
    v.below = true ∧ v.term.Wf ∧ (∀ d ∈ v.subst, d.Wf) ∧ ∀ j ∈ v.term.vars, ∃ d ∈ v.subst, j ∈ d.vars := by
  simp only [Variant.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, ht⟩, hs⟩, hv⟩ := h
  refine ⟨hb, wfD_sound _ ht, fun d hd => ?_, fun j hj => ?_⟩
  · rw [Array.all_eq_true] at hs
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hd
    exact wfD_sound _ (hs i hi)
  · rw [Dag.allVars_eq, List.all_eq_true] at hv
    have := hv j hj
    rw [Array.any_eq_true] at this
    obtain ⟨i, hi, hc⟩ := this
    exact ⟨_, Array.getElem_mem hi, by simpa using hc⟩

theorem ite_cases {α : Type} {P : Prop} [Decidable P] {a b c : α} (h : (if P then a else b) = c) :
    (P ∧ a = c) ∨ (¬ P ∧ b = c) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact .inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact .inr ⟨hp, h⟩

/-- The child of a unifier of the filter whose bindings of the term's
variables have those of an instance (`κ`) follows a rewrite step of the
instance and keeps its bindings. -/
theorem child_spec {th : Theory y} (g : th.Good) (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size)
    {fuel : Nat} {v : Variant y} (fo : FrameOk (Frame.of v)) (wf : v.term.Wf)
    {δ : Nat → Term (Sig y)} (hδ : ∀ j, HasSort (δ j) (v.sortFn j))
    (hn : ∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d))
    {u : Unifier y} (ug : UGood th (Frame.of v) u)
    {κ : Nat → Term (Sig y)} (hκ : ∀ j, HasSort (κ j) (u.tup.sorts.getD j .msg))
    (wit : ∀ p (hp : p < (Frame.of v).tv.size), p < (Frame.of v).nInt →
      EquivB (Dag.eval κ (u.tup.items.getD p (.var 0))) (δ (Frame.of v).tv[p]))
    {c : Option (Variant y)} (hc : child th fuel (Frame.of v) u = some c) :
    ∃ k, c = some k ∧ k.ok = true ∧ ∃ t, StepModulo (ruleRoot th.rules) (Dag.eval δ v.term) t ∧
      ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (k.sortFn j)) ∧ k.subst.size = v.subst.size ∧
        (∀ j (hv : j < v.subst.size) (hk : j < k.subst.size), EquivB (Dag.eval δ v.subst[j]) (Dag.eval η k.subst[j])) ∧
        Reduces (ruleRoot th.rules) t (Dag.eval η k.term) := by
  have hfv : (Frame.of v).v = v := rfl
  generalize Frame.of v = fr at fo ug wit hc hfv
  subst hfv
  obtain ⟨path, node, e, hat, he, so, cs_sound, hu⟩ := ug
  generalize ha : u.ans = a at cs_sound hu
  subst hu
  have csub : ∀ k ∈ (Site.of fr path node).cs.toList, k ∈ fr.tv.toList := fun k hk =>
    (fo.mem k).mpr (.inl (hat.vars_sub k ((so.mem k).mp hk)))
  have csbelow : ∀ k ∈ (Site.of fr path node).cs.toList, k < fr.v.sorts.size := fun k hk => fo.below k (csub k hk)
  have eo := Embedding.of_ok fo so.nodup csbelow
  rw [← so.em] at eo
  -- the sorts and items of the tuple
  have tsorts : (Tuple.embed (Site.of fr path node).em a.tup).sorts = a.sorts ++ (Site.of fr path node).em.sorts := by
    rw [Tuple.embed_sorts, cs_sound.tup, Tuple.make_sorts]
  have hκc : ∀ o, o < a.sorts.size → HasSort (κ o) (a.sorts.getD o .msg) := by
    intro o ho
    have := hκ o
    simp only [Site.unifier, tsorts, Array.getD_eq_getD_getElem?, Array.getElem?_append_left ho] at this ⊢
    exact this
  have hκo : ∀ p (hp : p < fr.tv.size), p < fr.nInt → HasSort (κ (a.sorts.size + p)) (fr.v.sortFn fr.tv[p]) := by
    intro p hp hpn
    have := hκ (a.sorts.size + p)
    simp only [Site.unifier, tsorts, Array.getD_eq_getD_getElem?] at this
    rwa [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left, eo.sorts_at p hp hpn,
      Option.getD_some] at this
  have msz : (Site.of fr path node).csorts.size = (Site.of fr path node).cs.size := by rw [so.csorts, Array.size_map]
  -- the items of the tuple
  have itemIn : ∀ p (hp : p < fr.tv.size), p < fr.nInt → ∀ i (hi : i < (Site.of fr path node).cs.size),
      (Site.of fr path node).cs[i] = fr.tv[p] →
      (Tuple.embed (Site.of fr path node).em a.tup).items.getD p (.var 0) = a.imgs.getD (e.sorts.size + i) (.var 0) := by
    intro p hp hpn i hi heq
    rw [Tuple.embed_items, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_zipIdx,
      eo.slot_in p hp hpn i (by rw [Array.getElem?_eq_getElem hi, heq])]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add]
    rw [cs_sound.tup, Tuple.make_items, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
      Array.getD_eq_getD_getElem?]
    have : i < min (e.sorts.size + (Site.of fr path node).csorts.size) a.imgs.size - e.sorts.size := by
      rw [cs_sound.size, msz]; omega
    simp only [this, ↓reduceIte]
  have itemOut : ∀ p (hp : p < fr.tv.size), p < fr.nInt → fr.tv[p] ∉ (Site.of fr path node).cs.toList →
      (Tuple.embed (Site.of fr path node).em a.tup).items.getD p (.var 0) = .var (a.sorts.size + p) := by
    intro p hp hpn hout
    rw [Tuple.embed_items, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_zipIdx,
      eo.slot_out p hp hpn hout]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add, cs_sound.tup, Tuple.make_sorts]
  have witIn : ∀ i (hi : i < (Site.of fr path node).cs.size),
      EquivB (Dag.eval κ (a.imgs.getD (e.sorts.size + i) (.var 0))) (δ (Site.of fr path node).cs[i]) := by
    intro i hi
    have hin : (Site.of fr path node).cs[i] ∈ fr.tv.toList := csub _ (Array.getElem_mem_toList hi)
    obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hin
    have hp' : p < fr.tv.size := by simpa using hp
    have hpe' : fr.tv[p] = (Site.of fr path node).cs[i] := by simpa using hpe
    have hpn : p < fr.nInt := by
      obtain ⟨p', hp'n, hp'e⟩ := (fo.term fr.tv[p]).mp
        (hat.vars_sub _ ((so.mem _).mp (by rw [hpe']; exact Array.getElem_mem_toList hi)))
      have hp'l : p' < fr.tv.size := (Array.getElem?_eq_some_iff.mp hp'e).1
      have : p' = p := (List.Nodup.getElem_inj fo.nodup (hi := by simpa using hp'l) (hj := hp)).mp
        (by simpa using (Array.getElem?_eq_some_iff.mp hp'e).2)
      omega
    have w := wit p hp' hpn
    simp only [Site.unifier] at w
    rw [itemIn p hp' hpn i hi hpe'.symm, hpe'] at w
    exact w
  -- the lifted unifier
  unfold child at hc
  simp only [Interrupt.guard, Site.unifier] at hc
  have ls := lift_spec (ne := e.sorts.size) fo so.nodup csub cs_sound.vars cs_sound.origin hκc hκo hδ
  obtain ⟨η, hη, heImg, htsize, htImg⟩ := ls
  have agree : ∀ k ∈ fr.tv.toList, EquivB (Dag.eval η ((lift fr e.sorts.size (Site.of fr path node).cs a).2.1.getD (fr.tvIdx.getD k 0) (.var 0))) (δ k) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hk
    have hp' : p < fr.tv.size := by simpa using hp
    simp only [Array.getElem_toList]
    rw [fo.idx p hp']
    by_cases hin : fr.tv[p] ∈ (Site.of fr path node).cs.toList
    · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hin
      have hi' : i < (Site.of fr path node).cs.size := by simpa using hi
      have hci' : (Site.of fr path node).cs[i] = fr.tv[p] := by simpa using hci
      have hpn : p < fr.nInt := by
        obtain ⟨p', hp'n, hp'e⟩ := (fo.term fr.tv[p]).mp (hat.vars_sub _ ((so.mem _).mp hin))
        have hp'l : p' < fr.tv.size := (Array.getElem?_eq_some_iff.mp hp'e).1
        have : p' = p := (List.Nodup.getElem_inj fo.nodup (hi := by simpa using hp'l) (hj := hp)).mp
          (by simpa using (Array.getElem?_eq_some_iff.mp hp'e).2)
        omega
      have hsz : e.sorts.size + i < a.imgs.size := by rw [cs_sound.size, msz]; omega
      rw [(htImg p hp').1 i hi' hci' hsz]
      have w := witIn i hi'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some, hci'] at w
      exact w
    · by_cases hpn : p < fr.nInt
      · rw [(htImg p hp').2.1 hin hpn]
        have w := wit p hp' hpn
        simp only [Site.unifier] at w
        rw [itemOut p hp' hpn hin, Dag.eval_var] at w
        exact w
      · rw [(htImg p hp').2.2 hin (by omega)]
        exact .refl _
  have agreeD : ∀ d ∈ fr.v.subst.toList ++ [fr.v.term], EquivB (Dag.eval δ d)
      (Dag.eval η (subst (fun k => (lift fr e.sorts.size (Site.of fr path node).cs a).2.1.getD (fr.tvIdx.getD k 0) (.var 0)) d)) := by
    intro d hd
    rw [eval_subst]
    refine Dag.eval_equiv d fun k hk => (agree k ((fo.mem k).mpr ?_)).symm
    rcases List.mem_append.mp hd with hd | hd
    · exact .inr ⟨d, hd, hk⟩
    · simp only [List.mem_singleton] at hd; subst hd; exact .inl hk
  rcases ite_cases hc with ⟨hred, -⟩ | ⟨-, hc⟩
  · exfalso
    obtain ⟨j, hj, hr⟩ := Array.any_eq_true.mp hred
    rw [Array.getElem_map] at hr
    apply reducibleC_sound g hr hη
    rw [normal_equiv _ (eval_norm _ _ η _)]
    have hj' : j < fr.v.subst.size := by simpa using hj
    have := agreeD fr.v.subst[j] (List.mem_append_left _ (Array.getElem_mem_toList hj'))
    exact (normal_equiv _ this).mp (hn _ (Array.getElem_mem hj'))
  · obtain ⟨t, ht, hw⟩ := Option.bind_eq_some_iff.mp hc
    rcases ite_cases hw with ⟨-, hw⟩ | ⟨hok, hw⟩
    · cases hw
    · simp only [Option.some.injEq] at hw
      subst hw
      refine ⟨_, rfl, by simpa [g.checked] using hok, ?_⟩
      -- the instance of the equation
      let out : Nat → Term (Sig y) := fun j => if j < a.sorts.size then κ j else .var ⟨j, .msg⟩
      have hout : ∀ j, HasSort (out j) (a.sorts.getD j .msg) := by
        intro j
        by_cases h : j < a.sorts.size
        · simp only [out, h, ↓reduceIte]; exact hκc j h
        · simp only [out, h, ↓reduceIte]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
          exact .var _
      have evout : ∀ i (h : i < a.imgs.size), Dag.eval out a.imgs[i] = Dag.eval κ a.imgs[i] := by
        intro i h
        apply Dag.eval_congr
        intro j hj
        simp [out, cs_sound.vars i h j hj]
      obtain ⟨ρ, sol, agreeρ⟩ := cs_sound.sol out
      let κ1 : Nat → Term (Sig y) := fun j =>
        if h : j < e.sorts.size ∧ j < a.imgs.size then Dag.eval κ (a.imgs[j]'h.2) else .var ⟨j, e.vs j⟩
      have hκ1 : ∀ j, HasSort (κ1 j) (e.vs j) := by
        intro j
        simp only [κ1]
        split
        · next h =>
          have := cs_sound.sorted out hout j h.2
          rw [evout j h.2] at this
          unfold cSorts at this
          rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h.1),
            Array.getElem?_toList, ← Array.getD_eq_getD_getElem?] at this
        · exact .var _
      have imsz : a.imgs.size = e.sorts.size + (Site.of fr path node).cs.size := by rw [cs_sound.size, msz]
      have lhs : EquivB (Dag.eval κ1 e.lhs) (Dag.eval δ node) := by
        refine (Dag.eval_equiv e.lhs fun j hj => ?_).trans (sol.trans ?_)
        · have hj1 := fits e he j hj
          have hj2 : j < a.imgs.size := by omega
          simp only [κ1, hj1, hj2, and_self, dite_true]
          rw [← evout j hj2]
          exact (agreeρ j hj2).symm
        · obtain ⟨σ, hσe, hσ⟩ := so.slot
          rw [hσe, eval_rename, eval_rename]
          refine Dag.eval_equiv node fun x hx => ?_
          obtain ⟨hlt, hcx⟩ := hσ x hx
          have hsz : e.sorts.size + σ x < a.imgs.size := by omega
          have := agreeρ (e.sorts.size + σ x) hsz
          rw [Nat.add_comm (σ x)]
          refine this.trans ?_
          rw [evout _ hsz]
          have w := witIn (σ x) hlt
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some] at w
          have hcx' : (Site.of fr path node).cs[σ x] = x := (Array.getElem?_eq_some_iff.mp hcx).2
          rwa [hcx'] at w
      have rhs : Dag.eval η (subst (fun j => (lift fr e.sorts.size (Site.of fr path node).cs a).1.getD j (.var 0)) e.rhs) =
          Dag.eval κ1 e.rhs := by
        rw [eval_subst]
        apply Dag.eval_congr
        intro j hj
        have hj1 := fits e he j ((g.eqs e he).bound j hj)
        have hj2 : j < a.imgs.size := by omega
        rw [heImg j hj1 hj2]
        simp only [κ1, hj1, hj2, and_self, dite_true]
      have base : StepModulo (ruleRoot th.rules) (Dag.eval δ node)
          (Dag.eval η (subst (fun j => (lift fr e.sorts.size (Site.of fr path node).cs a).1.getD j (.var 0)) e.rhs)) :=
        ⟨_, _, lhs.symm, .root (eqn_root he (g.eqs e he) hκ1), by rw [rhs]; exact .refl _⟩
      have step := rebuild_step hat wf base (θ := fun k =>
          (lift fr e.sorts.size (Site.of fr path node).cs a).2.1.getD (fr.tvIdx.getD k 0) (.var 0))
        (fun j hj => agree j ((fo.mem j).mpr (.inl hj)))
      rw [so.path] at ht
      have red := rebuildNf_sound g hη _ _ fuel _ path fr.v.term t ht
      refine ⟨_, step, η, hη, by simp, fun j hv hk => ?_, red⟩
      simp only [Array.getElem_map]
      exact (agreeD _ (List.mem_append_left _ (Array.getElem_mem_toList hv))).trans (eval_norm _ _ η _).symm

/-- The tuple of the unifier of an answer at a site. -/
theorem site_tuple {fr : Frame y} (fo : FrameOk fr) {path : List Nat} {node : D y} (hat : At fr.v.term path node)
    (so : SiteOk fr path node (Site.of fr path node)) {e : Eqn y} {a : CAnswer y}
    (cs_sound : CSound e (Site.of fr path node).node (Site.of fr path node).csorts a) :
    (Tuple.embed (Site.of fr path node).em a.tup).sorts = a.sorts ++ (Site.of fr path node).em.sorts ∧
    (Tuple.embed (Site.of fr path node).em a.tup).items.size = fr.nInt ∧
    (∀ p (hp : p < fr.tv.size), p < fr.nInt → (Site.of fr path node).em.sorts[p]? = some (fr.v.sortFn fr.tv[p])) ∧
    (∀ p (hp : p < fr.tv.size), p < fr.nInt → ∀ i (hi : i < (Site.of fr path node).cs.size),
      (Site.of fr path node).cs[i] = fr.tv[p] →
      (Tuple.embed (Site.of fr path node).em a.tup).items.getD p (.var 0) = a.imgs.getD (e.sorts.size + i) (.var 0)) ∧
    (∀ p (hp : p < fr.tv.size), p < fr.nInt → fr.tv[p] ∉ (Site.of fr path node).cs.toList →
      (Tuple.embed (Site.of fr path node).em a.tup).items.getD p (.var 0) = .var (a.sorts.size + p)) := by
  have csub : ∀ k ∈ (Site.of fr path node).cs.toList, k ∈ fr.tv.toList := fun k hk =>
    (fo.mem k).mpr (.inl (hat.vars_sub k ((so.mem k).mp hk)))
  have csbelow : ∀ k ∈ (Site.of fr path node).cs.toList, k < fr.v.sorts.size := fun k hk => fo.below k (csub k hk)
  have eo := Embedding.of_ok fo so.nodup csbelow
  rw [← so.em] at eo
  have msz : (Site.of fr path node).csorts.size = (Site.of fr path node).cs.size := by rw [so.csorts, Array.size_map]
  refine ⟨by rw [Tuple.embed_sorts, cs_sound.tup, Tuple.make_sorts], by rw [Tuple.embed_items]; simp [eo.slots_size],
    eo.sorts_at, fun p hp hpn i hi heq => ?_, fun p hp hpn hout => ?_⟩
  · rw [Tuple.embed_items, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_zipIdx,
      eo.slot_in p hp hpn i (by rw [Array.getElem?_eq_getElem hi, heq])]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add]
    rw [cs_sound.tup, Tuple.make_items, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
      Array.getD_eq_getD_getElem?]
    have : i < min (e.sorts.size + (Site.of fr path node).csorts.size) a.imgs.size - e.sorts.size := by
      rw [cs_sound.size, msz]; omega
    simp only [this, ↓reduceIte]
  · rw [Tuple.embed_items, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_zipIdx,
      eo.slot_out p hp hpn hout]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add, cs_sound.tup, Tuple.make_sorts]

theorem child_ok {th : Theory y} (g : th.Good) {fuel : Nat} {fr : Frame y} {u : Unifier y} {w : Variant y}
    (h : child th fuel fr u = some (some w)) : w.ok = true := by
  unfold child at h
  simp only [Interrupt.guard] at h
  rcases ite_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h
  · obtain ⟨t, -, hw⟩ := Option.bind_eq_some_iff.mp h
    rcases ite_cases hw with ⟨-, hw⟩ | ⟨hok, hw⟩
    · cases hw
    · simp only [Option.some.injEq] at hw
      subst hw
      simpa [g.checked] using hok

/-! ### The cache through a whole step -/

theorem eqs_fold_cache {th : Theory y} (g : th.Good)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {fuel : Nat} {site : Site y} :
    ∀ (es : List (Eqn y)), (∀ e ∈ es, e ∈ th.eqs) → ∀ (st st' : Step y), CacheOk th st.cache →
      es.foldl (fun acc e => acc.bind fun st => Interrupt.guard none fun _ => offerAt th fuel site e st) (some st) =
        some st' → CacheOk th st'.cache
  | [], _, st, st', hc, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h; exact hc
  | e :: es, hes, st, st', hc, h => by
    simp only [List.foldl_cons, Option.bind_some, Interrupt.guard] at h
    cases h1 : offerAt th fuel site e st with
    | none => rw [h1, foldl_bind_none] at h; cases h
    | some st1 =>
      rw [h1] at h
      exact eqs_fold_cache g inj fits es (fun e he => hes e (List.mem_cons_of_mem _ he)) st1 st'
        (offerAt_spec g inj fits (hes e List.mem_cons_self) hc h1).1 h

theorem collect_cache {th : Theory y} (g : th.Good)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {fuel : Nat} {fr : Frame y} :
    ∀ (ps : List (List Nat × D y)) (st st' : Step y), CacheOk th st.cache → collect th fuel fr ps st = some st' →
      CacheOk th st'.cache
  | [], st, st', hc, h => by
    simp only [collect, Option.some.injEq] at h
    subst h; exact hc
  | (path, node) :: rest, st, st', hc, h => by
    unfold collect at h
    dsimp only at h
    split at h
    · exact collect_cache g inj fits rest st st' hc h
    · split at h
      · cases h
      · obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [← Array.foldl_toList] at h1
        exact collect_cache g inj fits rest st1 st'
          (eqs_fold_cache g inj fits _ (fun e he => g.at_mem _ e (by simpa using he)) st st1 hc h1) h2

/-! ### The children -/

theorem foldlM_children {th : Theory y} {fuel : Nat} {fr : Frame y} :
    ∀ (l : List (Unifier y)) (acc out : Array (Variant y)),
      l.foldlM (fun out u => (child th fuel fr u).map fun c => match c with
        | some w => out.push w
        | none => out) acc = some out →
      (∀ w ∈ acc.toList, w ∈ out.toList) ∧
      (∀ u ∈ l, ∃ c, child th fuel fr u = some c ∧ ∀ w, c = some w → w ∈ out.toList) ∧
      (∀ w ∈ out.toList, w ∈ acc.toList ∨ ∃ u ∈ l, child th fuel fr u = some (some w))
  | [], acc, out, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun w hw => hw, fun u hu => absurd hu List.not_mem_nil, fun w hw => .inl hw⟩
  | u :: l, acc, out, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨acc1, h1, h2⟩ := h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨keep, all, src⟩ := foldlM_children l _ out h2
    refine ⟨fun w hw => keep w ?_, fun u' hu' => ?_, fun w hw => ?_⟩
    · cases c <;> simp [hw]
    · rcases List.mem_cons.mp hu' with rfl | hu'
      · exact ⟨c, hc, fun w hw => keep w (by subst hw; simp)⟩
      · exact all u' hu'
    · rcases src w hw with hw | ⟨u', hu', hc'⟩
      · cases c with
        | none => exact .inl hw
        | some w' =>
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact .inl hw
          · exact .inr ⟨u, List.mem_cons_self, hc⟩
      · exact .inr ⟨u', List.mem_cons_of_mem _ hu', hc'⟩

/-! ### The step -/

/-- `TheoryMaudeVariants.GoodVariant`. -/
structure GoodV (v : Variant y) : Prop where
  term : v.term.Wf
  subst : ∀ d ∈ v.subst, d.Wf
  slots : ∀ j ∈ v.term.vars, ∃ d ∈ v.subst, j ∈ d.vars

/-- `TheoryMaudeVariants.Descent`. -/
def DescentTh (th : Theory y) (v : Variant y) (kids : Array (Variant y)) : Prop :=
  ∀ δ : Nat → Term (Sig y), (∀ j, HasSort (δ j) (v.sortFn j)) →
    (∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d)) →
    SortedProducts (LhsHead th) (Dag.eval δ v.term) →
    ¬ Normal (ruleRoot th.rules) (Dag.eval δ v.term) →
    ∃ k ∈ kids.toList, ∃ u, StepModulo (ruleRoot th.rules) (Dag.eval δ v.term) u ∧
      ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (k.sortFn j)) ∧ k.subst.size = v.subst.size ∧
        (∀ j (hv : j < v.subst.size) (hk : j < k.subst.size),
          EquivB (Dag.eval δ v.subst[j]) (Dag.eval η k.subst[j])) ∧
        Reduces (ruleRoot th.rules) u (Dag.eval η k.term)

theorem narrow_parts {th : Theory y} (g : th.Good) {fuel : Nat} {c : UCache y} {v : Variant y}
    {kids : Array (Variant y)} {c' : UCache y} (h : narrow th fuel c v = some (kids, c')) :
    v.below = true ∧ ∃ st : Step y, collect th fuel (Frame.of v) (positions v.term).toList { filter := #[], cache := c } =
      some st ∧ c' = st.cache ∧
      st.filter.toList.foldlM (fun out u => (child th fuel (Frame.of v) u).map fun c => match c with
        | some w => out.push w
        | none => out) #[] = some kids := by
  unfold narrow at h
  rcases ite_cases h with ⟨-, h⟩ | ⟨hb, h⟩
  · cases h
  · refine ⟨by simpa [g.checked] using hb, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st, hst, out, hout, hret⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    exact ⟨st, hst, rfl, by rw [Array.foldlM_toList]; exact hout⟩

theorem narrow_spec' {th : Theory y} (g : th.Good) (coh : CoherentTh th)
    (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) (fuel : Nat) :
    ∃ Ok : UCache y → Prop, Ok {} ∧ (∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') ∧
      ∀ c v kids c', Ok c → GoodV v → narrow th fuel c v = some (kids, c') →
        DescentTh th v kids ∧ ∀ k ∈ kids.toList, GoodV k := by
  refine ⟨CacheOk th, cacheOk_empty th, fun c v kids c' hc h => ?_, fun c v kids c' hc gv h => ?_⟩
  · obtain ⟨-, st, hst, rfl, -⟩ := narrow_parts g h
    exact collect_cache g inj fits _ _ st hc hst
  · obtain ⟨hb, st, hst, rfl, hkids⟩ := narrow_parts g h
    have fo := Frame.of_ok hb
    obtain ⟨-, cov, mem, all⟩ := collect_spec g inj fits fo gv.term _ _ st
      (fun x hx => by
        have := mem_positions_sound (p := x.1) (node := x.2) (by simpa using hx)
        exact this) hc hst
    obtain ⟨-, childOf, src⟩ := foldlM_children _ _ _ hkids
    refine ⟨fun δ hδ hn ps hred => ?_, fun k hk => ?_⟩
    · -- a redex at a position
      have hvn : ∀ j ∈ v.term.vars, Normal (ruleRoot th.rules) (δ j) := by
        intro j hj
        obtain ⟨d, hd, hjd⟩ := gv.slots j hj
        exact normal_var d (gv.subst d hd) hjd (hn d hd)
      obtain ⟨path, node, hat, e, he, κ0, hκ0, hl⟩ := redex_at g coh indexed fits v.term gv.term ps hvn hred
      have hpos : (path.reverse, node) ∈ (positions v.term).toList := by
        have := mem_positions_complete hat
        simpa using this
      obtain ⟨answers, spec, so, covered⟩ := all _ hpos e he
      simp only [List.reverse_reverse] at spec so covered
      -- the solution of the canonical problem
      obtain ⟨σ, hσe, hσ⟩ := so.slot
      let cs := (Site.of (Frame.of v) path node).cs
      let ne := e.sorts.size
      let ρ0 : Nat → Term (Sig y) := fun i => if i < ne then κ0 i else δ (cs.getD (i - ne) 0)
      have hmem : ∀ x ∈ node.vars, x ∈ v.term.vars := hat.vars_sub
      have csn : ∀ i (hi : i < cs.size), Normal (ruleRoot th.rules) (δ cs[i]) := fun i hi =>
        hvn _ (hmem _ ((so.mem _).mp (Array.getElem_mem_toList hi)))
      have msz : (Site.of (Frame.of v) path node).csorts.size = cs.size := by rw [so.csorts, Array.size_map]
      have hsorted : ∀ i, i < ne + (Site.of (Frame.of v) path node).csorts.size →
          HasSort (ρ0 i) ((cSorts e (Site.of (Frame.of v) path node).csorts).getD i .msg) := by
        intro i hi
        unfold cSorts
        rw [List.getD_eq_getElem?_getD]
        by_cases h : i < ne
        · simp only [ρ0, h, ↓reduceIte]
          rw [List.getElem?_append_left (by simpa using h), Array.getElem?_toList]
          have := hκ0 i
          simp only [Eqn.vs, Array.getD_eq_getD_getElem?] at this
          exact this
        · have hcs : i - ne < cs.size := by rw [← msz]; omega
          simp only [ρ0, h, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hcs,
            Option.getD_some]
          rw [List.getElem?_append_right (by simp; omega), Array.getElem?_toList]
          simp only [Array.length_toList]
          rw [so.csorts, Array.getElem?_map, Array.getElem?_eq_getElem (by simpa using hcs)]
          exact hδ _
      have hsol : EquivB (Dag.eval ρ0 e.lhs) (Dag.eval ρ0 (rename (· + ne) (Site.of (Frame.of v) path node).node)) := by
        have l1 : Dag.eval ρ0 e.lhs = Dag.eval κ0 e.lhs := by
          apply Dag.eval_congr
          intro j hj
          simp [ρ0, ne, fits e (g.at_mem _ e he) j hj]
        have l2 : Dag.eval ρ0 (rename (· + ne) (Site.of (Frame.of v) path node).node) = Dag.eval δ node := by
          rw [hσe, eval_rename, eval_rename]
          apply Dag.eval_congr
          intro x hx
          obtain ⟨hlt, hcx⟩ := hσ x hx
          simp only [ρ0, show ¬ σ x + ne < ne by omega, ↓reduceIte, Nat.add_sub_cancel,
            Array.getD_eq_getD_getElem?]
          rw [show cs[σ x]? = some x from hcx]
          rfl
        rw [l1, l2]; exact hl
      rcases spec.1 ρ0 hsorted hsol with ⟨i, hi1, hi2, bad⟩ | ⟨a, ha, hd, δ', hδ', inst⟩
      · exfalso
        have hcs : i - ne < cs.size := by rw [← msz]; omega
        apply bad
        simp only [ρ0, show ¬ i < ne by omega, ↓reduceIte, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hcs, Option.getD_some]
        exact csn _ hcs
      · -- the offered unifier and the one of the filter covering it
        obtain ⟨w, hw, wi⟩ := covered a ha hd
        have wg : UGood th (Frame.of v) w := (mem w hw).resolve_left (by simp)
        have cs_sound := spec.2 a ha hd
        obtain ⟨tsorts, tsize, tsortsAt, itemIn, itemOut⟩ := site_tuple fo hat so cs_sound
        let n := a.sorts.size
        let κw : Nat → Term (Sig y) := fun j => if j < n then δ' j else
          if h : j - n < (Frame.of v).nInt ∧ j - n < (Frame.of v).tv.size then δ ((Frame.of v).tv[j - n]'h.2)
          else .var ⟨j, .msg⟩
        have hκw : ∀ j, HasSort (κw j)
            (((Site.of (Frame.of v) path node).unifier e a).tup.sorts.getD j .msg) := by
          intro j
          simp only [Site.unifier, tsorts, Array.getD_eq_getD_getElem?]
          by_cases h1 : j < n
          · simp only [κw, h1, ↓reduceIte]
            rw [Array.getElem?_append_left h1]
            have := hδ' j
            rwa [Array.getD_eq_getD_getElem?] at this
          · simp only [κw, h1, ↓reduceIte]
            rw [Array.getElem?_append_right (by omega)]
            split
            · next h2 =>
              rw [tsortsAt (j - n) h2.2 h2.1, Option.getD_some]
              exact hδ _
            · next h2 =>
              rw [Array.getElem?_eq_none]
              · exact .var _
              · have := (Embedding.of_ok fo so.nodup (fun k hk => fo.below k ((fo.mem k).mpr
                  (.inl (hat.vars_sub k ((so.mem k).mp hk)))))).sorts_size
                rw [← so.em] at this
                rw [this]
                have := fo.nInt_le
                omega
        obtain ⟨κ, hκ, eqs⟩ := wi.2 κw hκw
        have hwit : ∀ p (hp : p < (Frame.of v).tv.size), p < (Frame.of v).nInt →
            EquivB (Dag.eval κ (w.tup.items.getD p (.var 0))) (δ (Frame.of v).tv[p]) := by
          intro p hp hpn
          have hpw : p < w.tup.items.size := by
            rw [wi.1]; simp only [Site.unifier]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpw, Option.getD_some]
          refine (eqs p hpw).trans ?_
          simp only [Site.unifier]
          by_cases hin : (Frame.of v).tv[p] ∈ (Site.of (Frame.of v) path node).cs.toList
          · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hin
            have hi' : i < cs.size := by simpa using hi
            have hci' : cs[i] = (Frame.of v).tv[p] := by simpa using hci
            rw [itemIn p hp hpn i hi' hci']
            have hsz : ne + i < a.imgs.size := by rw [cs_sound.size, msz]; omega
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
            have e1 : Dag.eval κw a.imgs[ne + i] = Dag.eval δ' a.imgs[ne + i] := by
              apply Dag.eval_congr
              intro j hj
              simp [κw, n, cs_sound.vars _ hsz j hj]
            rw [e1]
            refine (inst (ne + i) hsz).symm.trans ?_
            simp only [ρ0, show ¬ ne + i < ne by omega, ↓reduceIte, Nat.add_sub_cancel_left,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some, hci']
            exact .refl _
          · rw [itemOut p hp hpn hin, Dag.eval_var]
            simp only [κw, n, show ¬ a.sorts.size + p < a.sorts.size by omega, ↓reduceIte, Nat.add_sub_cancel_left,
              hpn, hp, and_self, dite_true]
            exact .refl _
        obtain ⟨cw, hcw, toKids⟩ := childOf w (by simpa using hw)
        obtain ⟨k, rfl, -, t, step, η, hη, size, sub, red⟩ :=
          child_spec g fits fo gv.term hδ hn wg hκ hwit hcw
        exact ⟨k, toKids k rfl, t, step, η, hη, size, sub, red⟩
    · obtain ⟨u, -, hu⟩ := (src k hk).resolve_left (by simp)
      obtain ⟨-, hwf, hsf, hsl⟩ := Variant.ok_spec (child_ok g hu)
      exact ⟨hwf, hsf, hsl⟩

/-- Equations numbered by their places have distinct numbers. -/
theorem eqs_inj_of_idx {th : Theory y} (h : ∀ i (hi : i < th.eqs.size), th.eqs[i].idx = i) :
    ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e' := by
  intro e he e' he' hidx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem he
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem he'
  rw [h i hi, h j hj] at hidx
  subst hidx
  rfl

end Tamarin.MaudeVariants
