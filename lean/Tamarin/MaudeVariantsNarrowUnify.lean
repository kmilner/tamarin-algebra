import Tamarin.MaudeVariantsNarrowFacts
import Std.Data.HashMap.Lemmas

/-!
# The unifiers of a narrowing problem

`unifyFree` is `MaudeUnify.unify` with the free slots of each answer, and the
answers of the canonical problems that the step caches are sound and complete
(`canonical_spec`).
-/
namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

theorem range_append_drop {n m : Nat} (h : n ≤ m) : List.range n ++ (List.range m).drop n = List.range m := by
  have := List.take_append_drop n (List.range m)
  rw [List.take_range, Nat.min_eq_left h] at this
  exact this

theorem finishFree_match_eq.{u} : @finishFree.match_1.{u} y = @finish.match_1.{u} (Sig y) := by
  funext motive a b h1 h2
  cases a <;> cases b <;> rfl

theorem finishFree_match4_eq.{u} : @finishFree.match_4.{u} y = @MaudeUnify.constCsf.match_1.{u} (Sig y) := by
  funext motive a h1 h2
  cases a <;> rfl

theorem finishFree_map (r : Ranks (Sig y)) (k nOrig : Nat) (st : MaudeUnify.St (Sig y))
    (h : nOrig ≤ st.vals.size) :
    (finishFree r k nOrig st).map (fun o => (o.map Prod.fst).toList) = (finish r k nOrig st).map Option.toList := by
  unfold finishFree finish
  rw [Nat.max_eq_right h, range_append_drop h]
  simp only [finishFree_match_eq, finishFree_match4_eq]
  cases exploreAll st k (List.range st.vals.size) with
  | gaveUp => rfl
  | cycle c => dsimp only; split <;> rfl
  | done status order =>
    dsimp only
    split
    · rfl
    · split
      · rename_i heq1
        split
        · rfl
        · rename_i ub heq2
          exact absurd (heq1.symm.trans heq2) (by simp)
      · rename_i ub heq1
        split
        · rename_i heq2
          exact absurd (heq1.symm.trans heq2) (by simp)
        · rename_i ub' heq2
          have : ub = ub' := Option.some.inj (heq1.symm.trans heq2)
          subst this; rfl

theorem concatMap_map {α β γ : Type} (f : α → Res (List β)) (g : β → γ) :
    ∀ l : List α, (Res.concatMap f l).map (List.map g) = Res.concatMap (fun a => (f a).map (List.map g)) l
  | [] => rfl
  | a :: as => by
    have ih := concatMap_map f g as
    simp only [Res.concatMap]
    cases f a with
    | gaveUp => rfl
    | fail => exact ih
    | ok bs =>
      simp only [Res.map] at ih ⊢
      rw [← ih]
      cases Res.concatMap f as <;> simp

theorem concatMap_congr {α β : Type} {f g : α → Res (List β)} :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → Res.concatMap f l = Res.concatMap g l
  | [], _ => rfl
  | a :: as, h => by
    simp only [Res.concatMap]
    rw [h a List.mem_cons_self, concatMap_congr as fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The answers of `unifyFree` are those of `unify`, each with its free
slots. -/
theorem unifyFree_map (r : Ranks (Sig y)) (k : Nat) (sorts : List SortId) (eqs : List (D y × D y))
    (fit : ∀ p ∈ eqs, p.1.Fit sorts.length ∧ p.2.Fit sorts.length) :
    (unifyFree r k sorts eqs).map (List.map Prod.fst) = MaudeUnify.unify r k sorts eqs := by
  have fit0 : ∀ p ∈ eqs, p.1.Fit (start (s := Sig y) sorts).vals.size ∧
      p.2.Fit (start (s := Sig y) sorts).vals.size := by
    rw [start_size]; exact fit
  unfold unifyFree MaudeUnify.unify
  split
  · next h => rw [h]; rfl
  · next h => rw [h]; rfl
  · next st h =>
    rw [h]
    obtain ⟨b1, g1, -, -⟩ := solveAll_wf r k eqs _ (start_bounded sorts) fit0 h
    dsimp only
    cases hr : MaudeUnify.run r k st with
    | gaveUp => rfl
    | fail => rfl
    | ok L =>
      simp only [Res.bind]
      rw [concatMap_map]
      apply concatMap_congr
      intro st2 h2
      obtain ⟨-, g2, -, -⟩ := run_wf r k st b1 hr st2 h2
      have nle : sorts.length ≤ st2.vals.size := by
        have := (g1.trans g2).1; rw [start_size] at this; exact this
      rw [← finishFree_map r k sorts.length st2 nle]
      cases finishFree r k sorts.length st2 with
      | ok o => cases o <;> rfl
      | fail => rfl
      | gaveUp => rfl


/-! ### Renaming and Maude's normal form keep well-formedness and variables -/

theorem rename_wf (σ : Nat → Nat) : ∀ d : D y, d.Wf → (rename σ d).Wf := by
  intro d
  induction d using Dag.induct' with
  | var => intro; simp [rename, Dag.Wf]
  | atom => intro; simp [rename, Dag.Wf]
  | free f args ih =>
    intro h; simp only [Dag.Wf] at h; rw [rename]; simp only [Dag.Wf, List.length_map, List.length_attach]
    refine ⟨h.1, fun d hd => ?_⟩
    obtain ⟨⟨e, he⟩, -, rfl⟩ := List.mem_map.mp hd
    exact ih e he (h.2 e he)
  | comm f a b ia ib => intro h; simp only [Dag.Wf] at h; rw [rename]; simp only [Dag.Wf]; exact ⟨ia h.1, ib h.2⟩
  | ac f args ih =>
    intro h; simp only [Dag.Wf] at h; rw [rename]; simp only [Dag.Wf, List.length_map, List.length_attach]
    refine ⟨h.1, fun d hd => ?_⟩
    obtain ⟨⟨e, he⟩, -, rfl⟩ := List.mem_map.mp hd
    exact ih e he (h.2 e he)

theorem mem_vars_rename (σ : Nat → Nat) : ∀ (d : D y) (x : Nat), x ∈ (rename σ d).vars ↔ ∃ j ∈ d.vars, x = σ j := by
  intro d
  induction d using Dag.induct' with
  | var i => intro x; simp [rename, Dag.vars]
  | atom => intro x; simp [rename, Dag.vars]
  | free f args ih =>
    intro x; rw [rename, Dag.vars_free, Dag.vars_free]
    simp only [List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
      obtain ⟨j, hj, rfl⟩ := (ih e he x).mp hx
      exact ⟨j, ⟨e, he, hj⟩, rfl⟩
    · rintro ⟨j, ⟨e, he, hj⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, (ih e he _).mpr ⟨j, hj, rfl⟩⟩
  | comm f a b ia ib =>
    intro x; simp only [rename, Dag.vars, List.mem_append, ia, ib]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, .inl hj, rfl⟩
      · exact ⟨j, .inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact .inl ⟨j, hj, rfl⟩
      · exact .inr ⟨j, hj, rfl⟩
  | ac f args ih =>
    intro x; rw [rename, Dag.vars_ac, Dag.vars_ac]
    simp only [List.mem_flatMap, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
      obtain ⟨j, hj, rfl⟩ := (ih e he x).mp hx
      exact ⟨j, ⟨e, he, hj⟩, rfl⟩
    · rintro ⟨j, ⟨e, he, hj⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, (ih e he _).mpr ⟨j, hj, rfl⟩⟩

theorem norm_wf (r : Ranks (Sig y)) (so : Nat → Option SortId) : ∀ d : D y, d.Wf → (norm r so d).Wf := by
  intro d
  induction d using Dag.induct' with
  | var => intro; simp [norm, Dag.Wf]
  | atom => intro; simp [norm, Dag.Wf]
  | free f args ih =>
    intro h; simp only [Dag.Wf] at h; rw [norm]; simp only [Dag.Wf, List.length_map, List.length_attach]
    refine ⟨h.1, fun d hd => ?_⟩
    obtain ⟨⟨e, he⟩, -, rfl⟩ := List.mem_map.mp hd
    exact ih e he (h.2 e he)
  | comm f a b ia ib => intro h; simp only [Dag.Wf] at h; rw [norm]; exact Dag.wf_mkComm r so f (ia h.1) (ib h.2)
  | ac f args ih =>
    intro h; simp only [Dag.Wf] at h; rw [norm]
    refine Dag.wf_normAC r so f (by simpa using h.1) fun d hd => ?_
    obtain ⟨⟨e, he⟩, -, rfl⟩ := List.mem_map.mp hd
    exact ih e he (h.2 e he)

theorem mem_vars_norm (r : Ranks (Sig y)) (so : Nat → Option SortId) :
    ∀ (d : D y) {x : Nat}, x ∈ (norm r so d).vars → x ∈ d.vars := by
  intro d
  induction d using Dag.induct' with
  | var => intro x h; simpa [norm] using h
  | atom => intro x h; simpa [norm] using h
  | free f args ih =>
    intro x h; rw [norm, Dag.vars_free] at h; rw [Dag.vars_free]
    obtain ⟨_, he, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨e, hm⟩, -, rfl⟩ := List.mem_map.mp he
    exact List.mem_flatMap.mpr ⟨e, hm, ih e hm hx⟩
  | comm f a b ia ib =>
    intro x h; rw [norm] at h
    rcases Dag.mem_vars_mkComm h with h | h
    · simp [Dag.vars, ia h]
    · simp [Dag.vars, ib h]
  | ac f args ih =>
    intro x h; rw [norm] at h; rw [Dag.vars_ac]
    obtain ⟨_, he, hx⟩ := Dag.mem_vars_normAC h
    obtain ⟨⟨e, hm⟩, -, rfl⟩ := List.mem_map.mp he
    exact List.mem_flatMap.mpr ⟨e, hm, ih e hm hx⟩

end Tamarin.MaudeVariants
