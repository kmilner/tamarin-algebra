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


/-! ### The keys of the caches -/

theorem RKey.beq_eq (a b : RKey y) : (a == b) = (a.node == b.node && a.sorts == b.sorts) := by
  cases a; cases b; rfl

theorem CKey.beq_eq (a b : CKey y) :
    (a == b) = (a.eq == b.eq && (a.node == b.node && (a.ranks == b.ranks && (a.sorts == b.sorts && a.hash == b.hash)))) := by
  cases a; cases b; rfl

instance : LawfulBEq (RKey y) where
  eq_of_beq {a b} h := by
    rw [RKey.beq_eq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases a; cases b; simp_all
  rfl {a} := by rw [RKey.beq_eq]; simp

instance : LawfulBEq (CKey y) where
  eq_of_beq {a b} h := by
    rw [CKey.beq_eq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    cases a; cases b; simp_all
  rfl {a} := by rw [CKey.beq_eq]; simp

theorem hashMap_foldl_insert (l : List (Nat × Nat)) (m : Std.HashMap Nat Nat) (nd : (l.map Prod.fst).Nodup)
    (k j : Nat) (hm : (k, j) ∈ l) :
    (l.foldl (fun m (x : Nat × Nat) => match x with | (v, j) => m.insert v j) m)[k]? = some j := by
  induction l generalizing m with
  | nil => exact absurd hm List.not_mem_nil
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · have other : ∀ (l : List (Nat × Nat)) (m : Std.HashMap Nat Nat), k ∉ l.map Prod.fst →
          (l.foldl (fun m (x : Nat × Nat) => match x with | (v, j) => m.insert v j) m)[k]? = m[k]? := by
        intro l
        induction l with
        | nil => intro m _; rfl
        | cons z l ih' =>
          intro m hk
          simp only [List.foldl_cons]
          rw [ih' _ (fun h => hk (List.mem_cons_of_mem _ h)), Std.HashMap.getElem?_insert]
          have : (z.1 == k) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro h; exact hk (by simp [← h])
          simp [this]
      rw [other l _ nd.1, Std.HashMap.getElem?_insert]
      simp
    · exact ih _ nd.2 hm

/-! ### Reducibility through the memo -/

/-- Every reducible entry of the memo is reducible under every valuation of its
slots that respects their sorts. -/
def MemoOk (th : Theory y) (memo : Std.HashMap (RKey y) Bool) : Prop :=
  ∀ key : RKey y, memo[key]? = some true → ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (key.sorts.getD j .msg)) →
    ¬ Normal (ruleRoot th.rules) (Dag.eval τ key.node)

theorem memoOk_empty (th : Theory y) : MemoOk th {} := fun key h => by
  rw [Std.HashMap.getElem?_empty] at h; cases h

theorem reducibleMemo_spec {th : Theory y} (g : th.Good) {vs : Nat → SortId} {t : D y}
    {memo : Std.HashMap (RKey y) Bool} (hm : MemoOk th memo) :
    MemoOk th (reducibleMemo th vs t memo).2 ∧
      ((reducibleMemo th vs t memo).1 = true → ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (vs j)) →
        ¬ Normal (ruleRoot th.rules) (Dag.eval τ t)) := by
  -- the slots of the key
  have ext := dfsVars_extends t #[]
  have ond : (dfsVars #[] t).toList.Nodup := ext.nodup (by simp)
  have omem : ∀ x, x ∈ (dfsVars #[] t).toList ↔ x ∈ t.vars := fun x => by rw [ext.mem]; simp
  have slot : ∀ x ∈ t.vars, ∃ p, ∃ hp : p < (dfsVars #[] t).size, (dfsVars #[] t)[p] = x ∧
      ((dfsVars #[] t).zipIdx.foldl (fun m (v, j) => m.insert v j) ({} : Std.HashMap Nat Nat)).getD x 0 = p := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem ((omem x).mpr hx)
    refine ⟨p, by simpa using hp, by simpa using hpx, ?_⟩
    rw [← Array.foldl_toList, Array.toList_zipIdx, Std.HashMap.getD_eq_getD_getElem?,
      hashMap_foldl_insert _ _ (by rw [List.zipIdx_map_fst]; exact ond) x p
        (List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hp, hpx]))]
    rfl
  -- the key stands for the dag
  have back : ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) ((((dfsVars #[] t).map vs)).getD j .msg)) →
      ∃ ρ : Nat → Term (Sig y), (∀ j, HasSort (ρ j) (vs j)) ∧
        Dag.eval τ (rename (((dfsVars #[] t).zipIdx.foldl (fun m (v, j) => m.insert v j)
          ({} : Std.HashMap Nat Nat)).getD · 0) t) = Dag.eval ρ t := by
    intro τ hτ
    refine ⟨fun j => if j ∈ t.vars then τ (((dfsVars #[] t).zipIdx.foldl (fun m (v, j) => m.insert v j)
      ({} : Std.HashMap Nat Nat)).getD j 0) else .var ⟨j, vs j⟩, fun j => ?_, ?_⟩
    · dsimp only
      split
      · next hj =>
        obtain ⟨p, hp, hpx, hs⟩ := slot j hj
        rw [hs]
        have := hτ p
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hp, Option.map_some,
          Option.getD_some, hpx] at this
      · exact .var _
    · rw [eval_rename]
      apply Dag.eval_congr
      intro j hj
      simp [hj]
  have fwd : ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (vs j)) →
      ∃ τ' : Nat → Term (Sig y), (∀ j, HasSort (τ' j) ((((dfsVars #[] t).map vs)).getD j .msg)) ∧
        Dag.eval τ' (rename (((dfsVars #[] t).zipIdx.foldl (fun m (v, j) => m.insert v j)
          ({} : Std.HashMap Nat Nat)).getD · 0) t) = Dag.eval τ t := by
    intro τ hτ
    refine ⟨fun p => if h : p < (dfsVars #[] t).size then τ (dfsVars #[] t)[p] else .var ⟨p, .msg⟩,
      fun p => ?_, ?_⟩
    · dsimp only
      split
      · next h =>
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem h, Option.map_some,
          Option.getD_some]
        exact hτ _
      · next h =>
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using h)]
        exact .var _
    · rw [eval_rename]
      apply Dag.eval_congr
      intro j hj
      obtain ⟨p, hp, hpx, hs⟩ := slot j hj
      simp only [hs, hp, dite_true, hpx]
  unfold reducibleMemo
  split
  · exact ⟨hm, fun h => by simp at h⟩
  · exact ⟨hm, fun h => by simp at h⟩
  · dsimp only
    split
    · next r hr =>
      refine ⟨hm, fun hb τ hτ => ?_⟩
      subst hb
      obtain ⟨τ', hτ', e⟩ := fwd τ hτ
      rw [← e]
      exact hm _ hr τ' hτ'
    · next hr =>
      refine ⟨fun key hk τ hτ => ?_, fun hb τ hτ => reducibleC_sound g hb hτ⟩
      rw [Std.HashMap.getElem?_insert] at hk
      split at hk
      · next he =>
        have he := eq_of_beq he
        subst he
        simp only [Option.some.injEq] at hk
        obtain ⟨ρ, hρ, e⟩ := back τ hτ
        rw [e]
        exact reducibleC_sound g hk hρ
      · exact hm key hk τ hτ


/-! ### The answers of a canonical problem -/

/-- The sorts of the slots of the canonical problem of `e`: the equation's,
then those of the subterm's variables. -/
def cSorts (e : Eqn y) (csorts : Array SortId) : List SortId := e.sorts.toList ++ csorts.toList

/-- A kept answer of the canonical problem of `e` at `node` (over the slots
`i`, in the problem `ne + i`): the normalised image of every slot, well formed
over the answer's variables, a solution under every value of them, of the
slots' sorts when they have theirs. -/
structure CSound (e : Eqn y) (node : D y) (csorts : Array SortId) (a : CAnswer y) : Prop where
  size : a.imgs.size = e.sorts.size + csorts.size
  wf : ∀ i (h : i < a.imgs.size), (a.imgs[i]).Wf
  vars : ∀ i (h : i < a.imgs.size), ∀ j ∈ (a.imgs[i]).vars, j < a.sorts.size
  origin : a.origin.size = a.sorts.size
  sol : ∀ out : Nat → Term (Sig y), ∃ ρ : Nat → Term (Sig y),
    EquivB (Dag.eval ρ e.lhs) (Dag.eval ρ (rename (· + e.sorts.size) node)) ∧
    ∀ i (h : i < a.imgs.size), EquivB (ρ i) (Dag.eval out a.imgs[i])
  sorted : ∀ out : Nat → Term (Sig y), (∀ j, HasSort (out j) (a.sorts.getD j .msg)) →
    ∀ i (h : i < a.imgs.size), HasSort (Dag.eval out a.imgs[i]) ((cSorts e csorts).getD i .msg)
  tup : a.tup = Tuple.make (a.imgs.extract e.sorts.size (e.sorts.size + csorts.size)) a.sorts

/-- Every solution of the canonical problem that gives the slots their sorts
binds a variable of the subterm to a reducible term or is an instance of a
kept answer. -/
def CComplete (th : Theory y) (e : Eqn y) (node : D y) (csorts : Array SortId) (answers : Array (CAnswer y)) :
    Prop :=
  ∀ ρ : Nat → Term (Sig y), (∀ i, i < e.sorts.size + csorts.size → HasSort (ρ i) ((cSorts e csorts).getD i .msg)) →
    EquivB (Dag.eval ρ e.lhs) (Dag.eval ρ (rename (· + e.sorts.size) node)) →
    (∃ i, e.sorts.size ≤ i ∧ i < e.sorts.size + csorts.size ∧ ¬ Normal (ruleRoot th.rules) (ρ i)) ∨
    ∃ a ∈ answers.toList, a.dropped = false ∧ ∃ δ' : Nat → Term (Sig y), (∀ j, HasSort (δ' j) (a.sorts.getD j .msg)) ∧
      ∀ i (h : i < a.imgs.size), EquivB (ρ i) (Dag.eval δ' a.imgs[i])

def CSpec (th : Theory y) (e : Eqn y) (node : D y) (csorts : Array SortId) (answers : Array (CAnswer y)) : Prop :=
  CComplete th e node csorts answers ∧ ∀ a ∈ answers.toList, a.dropped = false → CSound e node csorts a

theorem foldl_push_spec {α β M : Type} (P : M → Prop) (Q : α → β → Prop) (F : Array β × M → α → Array β × M) :
    ∀ (L : List α) (out : Array β) (m : M), P m →
      (∀ x ∈ L, ∀ out m, P m → ∃ b, (F (out, m) x).1 = out.push b ∧ P (F (out, m) x).2 ∧ Q x b) →
      P (L.foldl F (out, m)).2 ∧ (∀ b ∈ out.toList, b ∈ (L.foldl F (out, m)).1.toList) ∧
        (∀ b ∈ (L.foldl F (out, m)).1.toList, b ∈ out.toList ∨ ∃ x ∈ L, Q x b) ∧
        ∀ x ∈ L, ∃ b ∈ (L.foldl F (out, m)).1.toList, Q x b
  | [], out, m, hm, _ => ⟨hm, fun _ h => h, fun _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  | x :: xs, out, m, hm, step => by
    obtain ⟨b, h1, h2, hq⟩ := step x List.mem_cons_self out m hm
    have e : F (out, m) x = (out.push b, (F (out, m) x).2) := Prod.ext h1 rfl
    simp only [List.foldl_cons]
    rw [e]
    obtain ⟨p, keep, src, all⟩ := foldl_push_spec P Q F xs (out.push b) _ h2
      (fun z hz => step z (List.mem_cons_of_mem _ hz))
    refine ⟨p, fun c hc => keep c (by simp [hc]), fun c hc => ?_, fun z hz => ?_⟩
    · rcases src c hc with hc | ⟨z, hz, hq'⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact .inl hc
        · exact .inr ⟨x, List.mem_cons_self, hq⟩
      · exact .inr ⟨z, List.mem_cons_of_mem _ hz, hq'⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨b, keep b (by simp), hq⟩
      · exact all z hz

theorem foldl_found {th : Theory y} (g : th.Good) {vs : Nat → SortId} :
    ∀ (ds : List (D y)) (found : Bool) (memo : Std.HashMap (RKey y) Bool), MemoOk th memo →
      MemoOk th (ds.foldl (fun (acc : Bool × Std.HashMap (RKey y) Bool) (d : D y) =>
        match acc with | (found, memo) => if found then (found, memo) else reducibleMemo th vs d memo) (found, memo)).2 ∧
      ((ds.foldl (fun (acc : Bool × Std.HashMap (RKey y) Bool) (d : D y) =>
        match acc with | (found, memo) => if found then (found, memo) else reducibleMemo th vs d memo) (found, memo)).1 = true →
      found = true ∨ ∃ d ∈ ds, ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (vs j)) →
        ¬ Normal (ruleRoot th.rules) (Dag.eval τ d))
  | [], found, memo, hm => ⟨hm, fun h => .inl h⟩
  | d :: ds, found, memo, hm => by
    simp only [List.foldl_cons]
    cases found with
    | true =>
      simp only [ite_true]
      exact ⟨(foldl_found g ds true memo hm).1, fun _ => .inl trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨m1, r1⟩ := reducibleMemo_spec (vs := vs) (t := d) g hm
      have e : reducibleMemo th vs d memo = ((reducibleMemo th vs d memo).1, (reducibleMemo th vs d memo).2) := rfl
      rw [e]
      obtain ⟨m2, r2⟩ := foldl_found g ds _ _ m1
      refine ⟨m2, fun h => .inr ?_⟩
      rcases r2 h with h1 | ⟨d', hd', bad⟩
      · exact ⟨d, List.mem_cons_self, r1 h1⟩
      · exact ⟨d', List.mem_cons_of_mem _ hd', bad⟩

end Tamarin.MaudeVariants
