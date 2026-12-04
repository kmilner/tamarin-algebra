import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowFacts
import Std.Data.HashMap.Lemmas

/-!
# The unifiers of a narrowing problem

`unifyFree` is `MaudeUnify.unify` with the free slots of each answer, and the
answers of the canonical problems that the step caches are sound and complete
(`canonical_spec`).
-/
namespace TamarinAlgebra.MaudeVariants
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

theorem foldl_push_spec' {α β M : Type} (P : M → Prop) (Q : α → β → Prop) {F : Array β × M → α → Array β × M}
    {L : List α} {out : Array β} {m : M} {res : Array β × M} (h : L.foldl F (out, m) = res) (hm : P m)
    (step : ∀ x ∈ L, ∀ out m, P m → ∃ b, (F (out, m) x).1 = out.push b ∧ P (F (out, m) x).2 ∧ Q x b) :
    P res.2 ∧ (∀ b ∈ res.1.toList, b ∈ out.toList ∨ ∃ x ∈ L, Q x b) ∧ ∀ x ∈ L, ∃ b ∈ res.1.toList, Q x b := by
  obtain ⟨p, -, src, all⟩ := foldl_push_spec P Q F L out m hm step
  rw [h] at p src all
  exact ⟨p, src, all⟩

theorem foldl_found {th : Theory y} (g : th.Good) {vs : Nat → SortId}
    (G : Bool × Std.HashMap (RKey y) Bool → D y → Bool × Std.HashMap (RKey y) Bool)
    (hG : ∀ f m d, G (f, m) d = if f then (f, m) else reducibleMemo th vs d m) :
    ∀ (ds : List (D y)) (found : Bool) (memo : Std.HashMap (RKey y) Bool), MemoOk th memo →
      MemoOk th (ds.foldl G (found, memo)).2 ∧
      ((ds.foldl G (found, memo)).1 = true →
      found = true ∨ ∃ d ∈ ds, ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (vs j)) →
        ¬ Normal (ruleRoot th.rules) (Dag.eval τ d))
  | [], found, memo, hm => ⟨hm, fun h => .inl h⟩
  | d :: ds, found, memo, hm => by
    simp only [List.foldl_cons, hG]
    cases found with
    | true =>
      simp only [ite_true]
      exact ⟨(foldl_found g G hG ds true memo hm).1, fun _ => .inl trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨m1, r1⟩ := reducibleMemo_spec (vs := vs) (t := d) g hm
      have e : reducibleMemo th vs d memo = ((reducibleMemo th vs d memo).1, (reducibleMemo th vs d memo).2) := rfl
      rw [e]
      obtain ⟨m2, r2⟩ := foldl_found g G hG ds _ _ m1
      refine ⟨m2, fun h => .inr ?_⟩
      rcases r2 h with h1 | ⟨d', hd', bad⟩
      · exact ⟨d, List.mem_cons_self, r1 h1⟩
      · exact ⟨d', List.mem_cons_of_mem _ hd', bad⟩

theorem foldl_found' {th : Theory y} (g : th.Good)
    {G : Bool × Std.HashMap (RKey y) Bool → D y → Bool × Std.HashMap (RKey y) Bool}
    {l : List (D y)} {mm memo1 : Std.HashMap (RKey y) Bool} {dropped : Bool} (hmm : MemoOk th mm)
    (heq : l.foldl G (false, mm) = (dropped, memo1)) (vs : Nat → SortId)
    (hG : ∀ f m d, G (f, m) d = if f then (f, m) else reducibleMemo th vs d m) :
    MemoOk th memo1 ∧ (dropped = true → ∃ d ∈ l, ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (vs j)) →
        ¬ Normal (ruleRoot th.rules) (Dag.eval τ d)) := by
  have := foldl_found g G hG l false mm hmm
  rw [heq] at this
  exact ⟨this.1, fun h => (this.2 h).resolve_left (by simp)⟩

theorem finishFree_free {r : Ranks (Sig y)} {k n : Nat} {st : MaudeUnify.St (Sig y)} {a : Answer (Sig y)}
    {free : Array Nat} (h : finishFree r k n st = .ok (some (a, free))) : free.size = a.sorts.length := by
  unfold finishFree at h
  split at h
  · cases h
  · split at h <;> cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · simp only [Res.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp

theorem unifyFree_free {r : Ranks (Sig y)} {k : Nat} {sorts : List SortId} {eqs : List (D y × D y)}
    {L : List (Answer (Sig y) × Array Nat)} (h : unifyFree r k sorts eqs = .ok L) :
    ∀ x ∈ L, x.2.size = x.1.sorts.length := by
  intro x hx
  unfold unifyFree at h
  split at h
  · cases h
  · simp only [Res.ok.injEq] at h; subst h; cases hx
  · cases hr : MaudeUnify.run r k _ with
    | ok Ls =>
      rw [hr] at h
      simp only [Res.bind] at h
      obtain ⟨st2, -, bs, hb, hxb⟩ := concatMap_ok_mem _ Ls L h x hx
      cases hf : finishFree r k sorts.length st2 with
      | ok o =>
        rw [hf] at hb
        simp only [Res.map, Res.ok.injEq] at hb
        subst hb
        cases o with
        | none => cases hxb
        | some p =>
          simp only [Option.toList_some, List.mem_singleton] at hxb
          subst hxb
          exact finishFree_free hf
      | fail => rw [hf] at hb; cases hb
      | gaveUp => rw [hf] at hb; cases hb
    | fail => rw [hr] at h; cases h
    | gaveUp => rw [hr] at h; cases h

theorem norm_images (r : Ranks (Sig y)) (so : Nat → Option SortId) (raw : Array (D y)) (ne m : Nat)
    (hsz : raw.size = ne + m) :
    (raw.extract 0 ne).map (norm r so) ++ (raw.extract ne (ne + m)).map (norm r so) = raw.map (norm r so) := by
  rw [Array.map_extract, Array.map_extract, Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
    Nat.max_eq_right (Nat.le_add_right _ _)]
  rw [Array.extract_eq_self_iff]
  right; simp [hsz]

/-- The answers of a canonical problem that `canonical` returns are complete,
the kept ones sound, and the memo stays sound. -/
theorem canonical_spec {th : Theory y} (g : th.Good) {fuel : Nat} {e : Eqn y} (he : e ∈ th.eqs)
    (fitl : ∀ j ∈ e.lhs.vars, j < e.sorts.size) {node : D y} (wfn : node.Wf) {ranks : Array Nat}
    {csorts : Array SortId} (fitn : ∀ j ∈ node.vars, j < csorts.size) {memo : Std.HashMap (RKey y) Bool}
    (hm : MemoOk th memo) {answers : Array (CAnswer y)} {memo' : Std.HashMap (RKey y) Bool}
    (h : canonical th fuel e (rename (· + e.sorts.size) node) ranks csorts memo = some (answers, memo')) :
    MemoOk th memo' ∧ CSpec th e node csorts answers := by
  have len : (cSorts e csorts).length = e.sorts.size + csorts.size := by simp [cSorts]
  have fit : ∀ p ∈ [(e.lhs, rename (· + e.sorts.size) node)],
      p.1.Fit (e.sorts.toList ++ csorts.toList).length ∧ p.2.Fit (e.sorts.toList ++ csorts.toList).length := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨⟨(g.eqs e he).lhs, fun j hj => by simp; have := fitl j hj; omega⟩,
      ⟨rename_wf _ node wfn, fun j hj => ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := (mem_vars_rename _ node j).mp hj
    have := fitn i hi
    simp; omega
  unfold canonical at h
  dsimp only at h
  split at h
  · cases h
  · next hu =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hm, fun ρ hρ sol => ?_, fun a ha => by simp at ha⟩
    have c := unify_complete (th.rt.ranks (narrowName e.names ranks e.sorts.size csorts.size)) fuel
      (e.sorts.toList ++ csorts.toList) _ fit ρ (by simpa using sol) (fun i hi => by
        have := hρ i (by simpa using hi)
        unfold cSorts at this
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this)
    rw [← unifyFree_map _ _ _ _ fit, hu] at c
    exact c.elim
  · next L hu =>
    simp only [Option.some.injEq] at h
    have hU : MaudeUnify.unify (th.rt.ranks (narrowName e.names ranks e.sorts.size csorts.size)) fuel
        (e.sorts.toList ++ csorts.toList) [(e.lhs, rename (· + e.sorts.size) node)] = .ok (L.map Prod.fst) := by
      rw [← unifyFree_map _ _ _ _ fit, hu]; rfl
    have hfree := unifyFree_free hu
    let Q : Answer (Sig y) × Array Nat → CAnswer y → Prop := fun x ca =>
      (ca.dropped = false → CSound e node csorts ca) ∧
      ((ca.dropped = true ∧ ∃ i, i < csorts.size ∧ ∀ τ : Nat → Term (Sig y), (∀ j, HasSort (τ j) (x.1.sortAt j)) →
          ¬ Normal (ruleRoot th.rules) (Dag.eval τ (x.1.image (e.sorts.size + i)))) ∨
        (ca.dropped = false ∧ ca.imgs.size = e.sorts.size + csorts.size ∧ (∀ j, ca.sorts.getD j .msg = x.1.sortAt j) ∧
          ∀ i (hi : i < ca.imgs.size), ∀ δ' : Nat → Term (Sig y),
            EquivB (Dag.eval δ' (x.1.image i)) (Dag.eval δ' ca.imgs[i])))
    obtain ⟨pm, src, all⟩ := foldl_push_spec' (MemoOk th) Q h hm (by
      rintro ⟨a, free⟩ hx out mm hmm
      obtain ⟨us1, us2, us3, us4, us5⟩ := unify_sound _ fuel _ _ fit hU (ans := a)
        (List.mem_map_of_mem (f := Prod.fst) hx)
      have hf : free.size = a.sorts.length := hfree _ hx
      have rawsz : a.images.toArray.size = e.sorts.size + csorts.size := by simp [us3]
      have img : ∀ i (hi : i < a.images.toArray.size), a.images.toArray[i] = a.image i := by
        intro i hi
        simp [Answer.image, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
      have sortAt : ∀ j, a.sorts.toArray.getD j .msg = a.sortAt j := by
        intro j; simp [Answer.sortAt, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      have iS : ∀ i, i < e.sorts.size + csorts.size → i < (e.sorts.toList ++ csorts.toList).length := by
        intro i hi; simpa using hi
      dsimp only
      have heq := (rfl : (Array.foldl (fun (x : Bool × Std.HashMap (RKey y) Bool) d =>
          if x.fst = true then (x.fst, x.snd)
          else reducibleMemo th (fun j => a.sorts.toArray.getD j SortId.msg) d x.snd)
        (false, mm) (Array.map (norm th.rt.vranks fun j => a.sorts.toArray[j]?)
          (a.images.toArray.extract e.sorts.size (e.sorts.size + csorts.size)))) = _)
      rw [← Array.foldl_toList] at heq
      obtain ⟨mo, fo⟩ := foldl_found' g hmm heq (fun j => a.sorts.toArray.getD j .msg) (fun _ _ _ => rfl)
      rw [Array.foldl_toList] at mo fo
      split
      · next hd =>
        refine ⟨_, rfl, mo, fun h => absurd (hd.symm.trans h) (by simp), .inl ⟨hd, ?_⟩⟩
        obtain ⟨d, hd', bad⟩ := fo hd
        rw [Array.toList_map, List.mem_map] at hd'
        obtain ⟨b, hb, rfl⟩ := hd'
        obtain ⟨i, hbi⟩ := List.mem_iff_getElem?.mp hb
        rw [Array.getElem?_toList, Array.getElem?_extract] at hbi
        split at hbi
        · next hi =>
          have hb' : a.image (e.sorts.size + i) = b := by
            simp only [Answer.image, List.getD_eq_getElem?_getD]
            rw [← List.getElem?_toArray, hbi]; rfl
          refine ⟨i, by rw [rawsz] at hi; omega, fun τ hτ normal => bad τ (fun j => by rw [sortAt]; exact hτ j) ?_⟩
          rw [normal_equiv _ (eval_norm _ _ τ b), ← hb']
          exact normal
        · cases hbi
      · next hd =>
        have hd : (Array.foldl (fun (x : Bool × Std.HashMap (RKey y) Bool) d =>
            if x.fst = true then (x.fst, x.snd)
            else reducibleMemo th (fun j => a.sorts.toArray.getD j SortId.msg) d x.snd)
          (false, mm) (Array.map (norm th.rt.vranks fun j => a.sorts.toArray[j]?)
            (a.images.toArray.extract e.sorts.size (e.sorts.size + csorts.size)))).fst = false := by simpa using hd
        have imgs := norm_images th.rt.vranks (fun j => a.sorts.toArray[j]?) a.images.toArray e.sorts.size
          csorts.size rawsz
        have get : ∀ i (hi : i < a.images.toArray.size),
            (a.images.toArray.map (norm th.rt.vranks fun j => a.sorts.toArray[j]?))[i]'(by simpa using hi) =
              norm th.rt.vranks (fun j => a.sorts.toArray[j]?) (a.image i) := by
          intro i hi; rw [Array.getElem_map, img i hi]
        refine ⟨_, rfl, mo, fun _ => ?_, .inr ⟨hd, ?_, fun j => sortAt j, ?_⟩⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only; rw [imgs]; simp [us3]
          · intro i hi
            simp only at hi ⊢
            simp only [imgs] at hi ⊢
            rw [get i (by simpa using hi)]
            exact norm_wf _ _ _ (us5 i (iS i (by simpa [us3] using hi)))
          · intro i hi j hj
            simp only at hi hj ⊢
            simp only [imgs] at hi hj
            rw [get i (by simpa using hi)] at hj
            have := us4 i (iS i (by simpa [us3] using hi)) j (mem_vars_norm _ _ _ hj)
            simpa using this
          · simp [hf]
          · intro out
            obtain ⟨ρ, sol, agree⟩ := us1 out
            refine ⟨ρ, by simpa using sol, fun i hi => ?_⟩
            simp only at hi ⊢
            simp only [imgs] at hi ⊢
            rw [get i (by simpa using hi)]
            exact (agree i (iS i (by simpa [us3] using hi))).trans (eval_norm _ _ out _).symm
          · intro out hout i hi
            simp only at hi ⊢
            simp only [imgs] at hi ⊢
            rw [get i (by simpa using hi)]
            have hi' := iS i (by simpa [us3] using hi)
            have := us2 out (fun j => by rw [← sortAt]; exact hout j) i hi'
            refine FinishProofs.hasSort_equiv (eval_norm _ _ out _).symm ?_
            unfold cSorts
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
          · simp only
            rw [imgs, ← Array.map_extract]
        · simp only; rw [imgs]; simp [us3]
        · intro i hi δ'
          simp only at hi ⊢
          simp only [imgs] at hi ⊢
          rw [get i (by simpa using hi)]
          exact (eval_norm _ _ δ' _).symm)
    refine ⟨pm, fun ρ hρ sol => ?_, fun ca hca hd => ?_⟩
    · have c := unify_complete (th.rt.ranks (narrowName e.names ranks e.sorts.size csorts.size)) fuel
        (e.sorts.toList ++ csorts.toList) _ fit ρ (by simpa using sol) (fun i hi => by
          have := hρ i (by simpa using hi)
          unfold cSorts at this
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this)
      rw [hU] at c
      obtain ⟨ans, hans, δ', hδ', inst⟩ := c
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hans
      obtain ⟨ca, hca, q⟩ := all x hx
      rcases q.2 with ⟨-, i, hi, bad⟩ | ⟨hd, hsz, hs, heqv⟩
      · exact .inl ⟨e.sorts.size + i, by omega, by omega, fun normal =>
          bad δ' hδ' ((normal_equiv _ (inst (e.sorts.size + i) (by simp; omega))).mp normal)⟩
      · exact .inr ⟨ca, hca, hd, δ', fun j => by rw [hs]; exact hδ' j,
          fun i hi => (inst i (by simp; omega)).trans (heqv i hi δ')⟩
    · rcases src ca hca with h | ⟨x, -, q⟩
      · simp at h
      · exact q.1 hd

/-- `canonical` keeps the memo sound, whatever the problem. -/
theorem canonical_memo {th : Theory y} (g : th.Good) {fuel : Nat} {e : Eqn y} {node' : D y} {ranks : Array Nat}
    {csorts : Array SortId} {memo : Std.HashMap (RKey y) Bool} (hm : MemoOk th memo)
    {answers : Array (CAnswer y)} {memo' : Std.HashMap (RKey y) Bool}
    (h : canonical th fuel e node' ranks csorts memo = some (answers, memo')) : MemoOk th memo' := by
  unfold canonical at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hm
  · next L hu =>
    simp only [Option.some.injEq] at h
    obtain ⟨pm, -, -⟩ := foldl_push_spec' (MemoOk th) (fun _ _ => True) h hm (by
      rintro ⟨a, free⟩ hx out mm hmm
      dsimp only
      have heq := (rfl : (Array.foldl (fun (x : Bool × Std.HashMap (RKey y) Bool) d =>
          if x.fst = true then (x.fst, x.snd)
          else reducibleMemo th (fun j => a.sorts.toArray.getD j SortId.msg) d x.snd)
        (false, mm) (Array.map (norm th.rt.vranks fun j => a.sorts.toArray[j]?)
          (a.images.toArray.extract e.sorts.size (e.sorts.size + csorts.size)))) = _)
      rw [← Array.foldl_toList] at heq
      obtain ⟨mo, -⟩ := foldl_found' g hmm heq (fun j => a.sorts.toArray.getD j .msg) (fun _ _ _ => rfl)
      rw [Array.foldl_toList] at mo
      split
      · exact ⟨_, rfl, mo, trivial⟩
      · exact ⟨_, rfl, mo, trivial⟩)
    exact pm

end TamarinAlgebra.MaudeVariants
