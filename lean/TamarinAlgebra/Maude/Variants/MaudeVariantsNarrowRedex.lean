import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowPositions
import TamarinAlgebra.Rewrite.ContextualReduction
import TamarinAlgebra.Theory.DH.DHProduct
import TamarinAlgebra.Maude.Unify.MaudeUnifyFinishProofs

/-!
# Where a reducible instance of a variant's term is reducible

A rewrite at the subterm at a position of a term is a rewrite of the term
(`rebuild_step`), and a reducible instance of a well-formed term whose
variables have normal values, under a coherent theory, has an instance of the
left side of an equation at a position whose top symbol indexes it
(`redex_at`).
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-! ### Rewriting at a position -/

theorem removeOne_of_mem : ∀ {a : D y} {args : List (D y)}, a ∈ args →
    ∃ others, removeOne a args = some others ∧ args.Perm (a :: others)
  | _, [], h => absurd h List.not_mem_nil
  | a, z :: zs, h => by
    unfold removeOne
    split
    · next hb =>
      rw [(Dag.beq_iff (s := Sig y) _ _).mp hb]
      exact ⟨zs, rfl, .refl _⟩
    · next hb =>
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd ((Dag.beq_iff (s := Sig y) _ _).mpr rfl) hb
      · obtain ⟨others, ho, hp⟩ := removeOne_of_mem h
        rw [ho]
        exact ⟨z :: others, rfl, (hp.cons z).trans (.swap a z others)⟩

theorem stepModulo_free {R : Root (Sig y)} {f : Nat} {xs ys : Fin ((Sig y).arity f) → Term (Sig y)}
    (i0 : Fin ((Sig y).arity f)) (st : StepModulo R (xs i0) (ys i0)) (rest : ∀ i, i ≠ i0 → EquivB (xs i) (ys i)) :
    StepModulo R (.free f xs) (.free f ys) := by
  obtain ⟨a', b', ea, hs, eb⟩ := st
  let xs' : Fin ((Sig y).arity f) → Term (Sig y) := fun i => if i = i0 then a' else xs i
  have h1 : EquivB (@Term.free (Sig y) f xs) (@Term.free (Sig y) f xs') := .free (sig := Sig y) f _ _ fun i => by
    by_cases h : i = i0
    · subst h; simpa [xs'] using ea
    · simpa [xs', h] using EquivB.refl (xs i)
  have hs' : Rewriting.Step R (xs' i0) b' := by simpa [xs'] using hs
  have h2 := Rewriting.Step.free (sig := Sig y) f xs' i0 hs'
  refine ⟨_, _, h1, h2, .free (sig := Sig y) f _ _ fun i => ?_⟩
  by_cases h : i = i0
  · subst h; simpa using eb
  · simpa [xs', h] using rest i h

theorem inst_equiv {t : D y} {δ η : Nat → Term (Sig y)} {θ : Nat → D y}
    (agree : ∀ j ∈ t.vars, EquivB (Dag.eval η (θ j)) (δ j)) (d : D y) (hd : ∀ j ∈ d.vars, j ∈ t.vars) :
    EquivB (Dag.eval δ d) (Dag.eval η (subst θ d)) := by
  rw [eval_subst]
  exact Dag.eval_equiv d fun j hj => (agree j (hd j hj)).symm

theorem stepModulo_of_equiv_left {R : Root (Sig y)} {a b c : Term (Sig y)} (e : EquivB a b)
    (h : StepModulo R b c) : StepModulo R a c := by
  obtain ⟨a', b', ea, hs, eb⟩ := h
  exact ⟨a', b', e.trans ea, hs, eb⟩

/-- A rewrite step at the subterm at a position, with the rest instantiated
by `θ`, is a rewrite step of the term. -/
theorem rebuild_step {R : Root (Sig y)} {t node : D y} {path : List Nat} (hat : At t path node) (wf : t.Wf)
    {δ η : Nat → Term (Sig y)} {θ : Nat → D y} {repl : D y}
    (base : StepModulo R (Dag.eval δ node) (Dag.eval η repl))
    (agree : ∀ j ∈ t.vars, EquivB (Dag.eval η (θ j)) (δ j)) :
    StepModulo R (Dag.eval δ t) (Dag.eval η (rebuild θ t path repl)) := by
  induction hat with
  | here => simpa [rebuild] using base
  | @free f args j a rest node hj _ ih =>
    simp only [Dag.Wf] at wf
    have ha := List.mem_of_getElem? hj
    have hjl : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
    have hjf : j < (Sig y).arity f := by show j < (y.free.getD f (#[], .msg)).1.size; rw [← wf.1]; exact hjl
    have sub : ∀ d ∈ args, ∀ i ∈ d.vars, i ∈ (Dag.free f args).vars := fun d hd i hi => by
      rw [Dag.vars_free]; exact List.mem_flatMap.mpr ⟨d, hd, hi⟩
    simp only [rebuild]
    rw [Dag.eval_free, Dag.eval_free]
    apply stepModulo_free ⟨j, hjf⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, hj, Option.map_some,
        Nat.zero_add, beq_self_eq_true, ite_true, Option.getD_some]
      exact ih (wf.2 a ha) base (fun i hi => agree i (sub a ha i hi))
    · intro i hi
      have hij : i.val ≠ j := fun h => hi (Fin.ext h)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
      cases hb : args[i.val]? with
      | none => exact .refl _
      | some b =>
        simp only [Option.map_some, Option.getD_some, beq_iff_eq, hij, ite_false]
        exact inst_equiv agree b fun k hk => sub b (List.mem_of_getElem? hb) k hk
  | @left f a b rest node _ ih =>
    simp only [Dag.Wf] at wf
    simp only [rebuild, beq_self_eq_true, ite_true]
    rw [Dag.eval_comm, Dag.eval_comm]
    obtain ⟨a', b', ea, hs, eb⟩ := ih wf.1 base (fun i hi => agree i (by simp [Dag.vars, hi]))
    exact ⟨_, _, .comm_congr f ea (.refl _), .comm_left f _ hs,
      .comm_congr f eb (inst_equiv agree b fun i hi => by simp [Dag.vars, hi])⟩
  | @right f a b rest node _ ih =>
    simp only [Dag.Wf] at wf
    simp only [rebuild, Nat.reduceBEq, Bool.false_eq_true, ite_false]
    rw [Dag.eval_comm, Dag.eval_comm]
    obtain ⟨a', b', ea, hs, eb⟩ := ih wf.2 base (fun i hi => agree i (by simp [Dag.vars, hi]))
    exact ⟨_, _, .comm_congr f (.refl _) ea, .comm_right f _ hs,
      .comm_congr f (inst_equiv agree a fun i hi => by simp [Dag.vars, hi]) eb⟩
  | @ac f args j a m rest node hj _ ih =>
    simp only [Dag.Wf] at wf
    have ha := mem_of_runsOf (List.mem_of_getElem? hj)
    have sub : ∀ d ∈ args, ∀ i ∈ d.vars, i ∈ (Dag.ac f args).vars := fun d hd i hi => by
      rw [Dag.vars_ac]; exact List.mem_flatMap.mpr ⟨d, hd, hi⟩
    obtain ⟨others, ho, hp⟩ := removeOne_of_mem ha
    have hne : others ≠ [] := by
      intro h; subst h; have := hp.length_eq; simp at this; omega
    simp only [rebuild, hj, ho, Option.getD_some]
    rw [Dag.eval_ac, Dag.eval_ac]
    refine (stepModulo_of_equiv_left (Dag.product_perm f (hp.map (Dag.eval δ))) ?_)
    rw [List.map_cons, List.map_cons, Dag.product_cons _ (by simpa using hne),
      Dag.product_cons _ (by simpa using hne)]
    obtain ⟨a', b', ea, hs, eb⟩ := ih (wf.2 a ha) base (fun i hi => agree i (sub a ha i hi))
    refine ⟨_, _, .ac_congr f ea (.refl _), .ac_left f _ hs, .ac_congr f eb ?_⟩
    rw [List.map_map]
    exact Dag.product_map_congr f others _ _ fun d hd =>
      inst_equiv agree d fun i hi => sub d (hp.symm.subset (List.mem_cons_of_mem _ hd)) i hi

/-! ### A redex of a reducible instance -/

/-- `TheoryMaudeVariants.ProductsSorted`: every AC product of the term whose
operator satisfies `P` has the sort of its operator. -/
def SortedProducts {s : Signature} (P : s.ACSym → Prop) : Term s → Prop
  | .var _ => True
  | .atom _ => True
  | .free _ args => ∀ i, SortedProducts P (args i)
  | .comm _ a b => SortedProducts P a ∧ SortedProducts P b
  | .ac f a b => (P f → HasSort (.ac f a b) (s.acSort f)) ∧ SortedProducts P a ∧ SortedProducts P b

/-- The AC operator `f` is at the top of the left side of an equation of the
theory: a product of `f` can be an instance of a left side, or one factor
more than one. -/
def LhsHead (th : Theory y) (f : Nat) : Prop :=
  ∃ e ∈ th.eqs, ∃ ps, e.lhs = .ac f ps

/-- `TheoryMaudeVariants.Coherent`: a product with one factor more than an
instance of an AC-headed left side is an instance of a left side. -/
def CoherentTh (th : Theory y) : Prop :=
  ∀ e ∈ th.eqs, ∀ f ps, e.lhs = .ac f ps → ∃ e' ∈ th.eqs,
    (Tuple.make #[e'.lhs] e'.sorts).Inst (Tuple.make #[.ac f (ps ++ [.var e.sorts.size])]
      (e.sorts.push (y.ac.getD f .msg).toSort))

@[simp] theorem Tuple.make_items (items : Array (D y)) (sorts : Array SortId) :
    (Tuple.make items sorts).items = items := rfl

@[simp] theorem Tuple.make_sorts (items : Array (D y)) (sorts : Array SortId) :
    (Tuple.make items sorts).sorts = sorts := rfl

/-- The head of the terms of a top key. -/
def keyHead : Nat × Nat → Head (Sig y)
  | (0, f) => .free f
  | (1, f) => .comm f
  | (_, f) => .ac f

theorem head_eval {d : D y} (wf : d.Wf) {k : Nat × Nat} (hk : topKey d = some k) (ρ : Nat → Term (Sig y)) :
    ConstructorVariants.head (Dag.eval ρ d) = keyHead k := by
  cases d with
  | free f args => simp only [topKey, Option.some.injEq] at hk; subst hk; rw [Dag.eval_free]; rfl
  | comm f a b => simp only [topKey, Option.some.injEq] at hk; subst hk; rw [Dag.eval_comm]; rfl
  | ac f args =>
    simp only [topKey, Option.some.injEq] at hk; subst hk
    simp only [Dag.Wf] at wf
    rw [Dag.eval_ac]
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (show args ≠ [] by intro h; simp [h] at wf)
    rw [List.map_cons, Dag.product_cons _ (by simp; intro h; simp [h] at wf)]
    rfl
  | var => simp [topKey] at hk
  | atom => simp [topKey] at hk

theorem topKey_eq_of_head {d d' : D y} {k k' : Nat × Nat} (hk : topKey d = some k) (hk' : topKey d' = some k')
    (h : keyHead (y := y) k = keyHead k') : topKey d = topKey d' := by
  cases d <;> cases d' <;> simp only [topKey, Option.some.injEq, reduceCtorEq] at hk hk' <;>
    subst hk hk' <;> simp_all [keyHead, topKey]

/-- A root step of the theory is an instance of an equation. -/
theorem rule_inst {th : Theory y} (g : th.Good) {p q : Term (Sig y)} (h : ruleRoot th.rules p q) :
    ∃ e ∈ th.eqs, ∃ κ : Nat → Term (Sig y), (∀ j, HasSort (κ j) (e.vs j)) ∧
      p = Dag.eval κ e.lhs ∧ q = Dag.eval κ e.rhs := by
  obtain ⟨r, hr, σ, rfl, rfl⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  have he' : e ∈ th.eqs := by simpa using he
  refine ⟨e, he', fun j => σ.image ⟨j, e.vs j⟩, fun j => σ.sorted _, ?_, ?_⟩
  · simp only [Eqn.rule, Substitution.apply]
    rw [Dag.eval_subst _ _ _ (g.eqs e he').lhs]
    rfl
  · simp only [Eqn.rule, Substitution.apply]
    rw [Dag.eval_subst _ _ _ (g.eqs e he').rhs]
    rfl

/-- The instance of the left side of an equation of the theory at the subterm
`node`, the equation among those of the top symbol of `node`. -/
def RootRedex (th : Theory y) (δ : Nat → Term (Sig y)) (node : D y) : Prop :=
  ∃ e ∈ th.at (topKey node), ∃ κ : Nat → Term (Sig y), (∀ j, HasSort (κ j) (e.vs j)) ∧
    EquivB (Dag.eval κ e.lhs) (Dag.eval δ node)

theorem rootRedex_of {th : Theory y} (g : th.Good)
    (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    {δ : Nat → Term (Sig y)} {node : D y} (wf : node.Wf) {k0 : Nat × Nat} (hk0 : topKey node = some k0)
    {e : Eqn y} (he : e ∈ th.eqs) {κ : Nat → Term (Sig y)} (hκ : ∀ j, HasSort (κ j) (e.vs j))
    (eq : EquivB (Dag.eval κ e.lhs) (Dag.eval δ node)) : RootRedex th δ node := by
  obtain ⟨k, hk, hat⟩ := indexed e he
  have heads := eq.head_eq
  change ConstructorVariants.head _ = ConstructorVariants.head _ at heads
  rw [head_eval (g.eqs e he).lhs hk, head_eval wf hk0] at heads
  have := topKey_eq_of_head hk hk0 heads
  rw [hk] at this
  exact ⟨e, this ▸ hat, κ, hκ, eq⟩

theorem flatten_fold [DecidableEq (Sig y).ACSym] (f : (Sig y).ACSym) (t : Term (Sig y)) (ts : List (Term (Sig y))) :
    ACRepresentation.flatten f (ACRepresentation.fold f t ts) =
      ACRepresentation.flatten f t ++ ts.flatMap (ACRepresentation.flatten f) := by
  induction ts generalizing t with
  | nil => simp [ACRepresentation.fold]
  | cons u us ih => simp [ACRepresentation.fold, ACRepresentation.flatten, ih]

theorem mem_flatten_product [DecidableEq (Sig y).ACSym] (f : (Sig y).ACSym) {ts : List (Term (Sig y))}
    (hne : ts ≠ []) {x : Term (Sig y)} (h : x ∈ ACRepresentation.flatten f (Dag.product f ts)) :
    ∃ t ∈ ts, x ∈ ACRepresentation.flatten f t := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts =>
    simp only [Dag.product, flatten_fold, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨u, hu, h⟩
    · exact ⟨t, List.mem_cons_self, h⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem sortedProducts_fold {P : (Sig y).ACSym → Prop} {f : (Sig y).ACSym} :
    ∀ {t : Term (Sig y)} {ts : List (Term (Sig y))}, SortedProducts P (ACRepresentation.fold f t ts) →
      ∀ u ∈ t :: ts, SortedProducts P u
  | t, [], h, u, hu => by simp only [List.mem_singleton] at hu; subst hu; exact h
  | t, v :: vs, h, u, hu => by
    simp only [ACRepresentation.fold, SortedProducts] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.2.1
    · exact sortedProducts_fold h.2.2 u hu

theorem runsOf_complete : ∀ {args : List (D y)} {a : D y}, a ∈ args → ∃ (j m : Nat), (runsOf args)[j]? = some (a, m)
  | [], _, h => absurd h List.not_mem_nil
  | d :: ds, a, h => by
    unfold runsOf
    split
    · next e k rest hr =>
      split
      · next hb =>
        have hde : d = e := (Dag.beq_iff (s := Sig y) _ _).mp hb
        rcases List.mem_cons.mp h with rfl | h
        · refine ⟨0, k + 1, ?_⟩; simp [hde]
        · obtain ⟨j, m, hj⟩ := runsOf_complete h
          rw [hr] at hj
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
            refine ⟨0, k + 1, ?_⟩; simp [hj.1]
          | succ j => exact ⟨j + 1, m, by simpa using hj⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, 1, rfl⟩
        · obtain ⟨j, m, hj⟩ := runsOf_complete h
          rw [hr] at hj
          exact ⟨j + 1, m, by simpa using hj⟩
    · next hr =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, 1, rfl⟩
      · obtain ⟨j, m, hj⟩ := runsOf_complete h
        rw [hr] at hj; simp at hj

theorem not_normal_iff {R : Root (Sig y)} {t : Term (Sig y)} : ¬ Normal R t ↔ ∃ u, StepModulo R t u := by
  simp [Normal]

/-- A reducible instance of a well-formed term whose variables have normal
values and whose products of the operators of left sides are sorted has an instance of the left side of an
equation at a position, the equation among those of the position's top
symbol: at a part of a product, through coherence. -/
theorem redex_at {th : Theory y} (g : th.Good) (coh : CoherentTh th)
    (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) {δ : Nat → Term (Sig y)} :
    ∀ t : D y, t.Wf → SortedProducts (LhsHead th) (Dag.eval δ t) → (∀ j ∈ t.vars, Normal (ruleRoot th.rules) (δ j)) →
      ¬ Normal (ruleRoot th.rules) (Dag.eval δ t) → ∃ path node, At t path node ∧ RootRedex th δ node := by
  intro t
  induction t using Dag.induct' with
  | var j =>
    intro _ _ hv hn
    rw [Dag.eval_var] at hn
    exact absurd (hv j (by simp [Dag.vars])) hn
  | atom a =>
    intro _ _ _ hn
    obtain ⟨u, a', b', ea, st, -⟩ := not_normal_iff.mp hn
    rw [Dag.eval_atom] at ea
    have heads := ea.head_eq
    cases st with
    | root h =>
      obtain ⟨e, he, κ, -, rfl, -⟩ := rule_inst g h
      obtain ⟨k, hk, -⟩ := indexed e he
      change ConstructorVariants.head _ = ConstructorVariants.head _ at heads
      rw [head_eval (g.eqs e he).lhs hk] at heads
      revert heads
      unfold keyHead
      split <;> exact fun h => nomatch h
    | free => exact nomatch heads
    | comm_left => exact nomatch heads
    | comm_right => exact nomatch heads
    | ac_left => exact nomatch heads
    | ac_right => exact nomatch heads
  | free f args ih =>
    intro wf ps hv hn
    have wf' := wf
    simp only [Dag.Wf] at wf'
    have sub : ∀ d ∈ args, ∀ i ∈ d.vars, i ∈ (Dag.free f args).vars := fun d hd i hi => by
      rw [Dag.vars_free]; exact List.mem_flatMap.mpr ⟨d, hd, hi⟩
    rw [Dag.eval_free] at hn ps
    obtain ⟨u, hu⟩ := not_normal_iff.mp hn
    rcases (ContextualReduction.free_iff f _ u).mp hu with ⟨p, q, ep, hr, -⟩ | ⟨i, v, st, -⟩
    · obtain ⟨e, he, κ, hκ, rfl, -⟩ := rule_inst g hr
      refine ⟨[], _, .here _, rootRedex_of g indexed wf rfl he hκ ?_⟩
      rw [Dag.eval_free]; exact ep.symm
    · have hi : i.val < args.length := by rw [wf'.1]; exact i.isLt
      have ha := List.getElem_mem hi
      have child : ¬ Normal (ruleRoot th.rules) (Dag.eval δ args[i.val]) := by
        rw [← Dag.getD_map_eval δ args i hi]
        exact fun h => h v st
      have psi : SortedProducts (LhsHead th) (Dag.eval δ args[i.val]) := by
        have : SortedProducts (LhsHead th) ((List.map (Dag.eval δ) args).getD i.val Dag.dflt) := ps i
        rwa [Dag.getD_map_eval δ args i hi] at this
      obtain ⟨path, node, hat, hr⟩ := ih _ ha (wf'.2 _ ha) psi (fun j hj => hv j (sub _ ha j hj)) child
      exact ⟨i.val :: path, node, .free (List.getElem?_eq_getElem hi) hat, hr⟩
  | comm f a b ia ib =>
    intro wf ps hv hn
    have wf' := wf
    simp only [Dag.Wf] at wf'
    rw [Dag.eval_comm] at hn ps
    obtain ⟨u, hu⟩ := not_normal_iff.mp hn
    rcases (ContextualReduction.comm_iff f _ _ u).mp hu with ⟨p, q, ep, hr, -⟩ | ⟨v, st, -⟩ | ⟨v, st, -⟩
    · obtain ⟨e, he, κ, hκ, rfl, -⟩ := rule_inst g hr
      refine ⟨[], _, .here _, rootRedex_of g indexed wf rfl he hκ ?_⟩
      rw [Dag.eval_comm]; exact ep.symm
    · obtain ⟨path, node, hat, hr⟩ := ia wf'.1 ps.1 (fun j hj => hv j (by simp [Dag.vars, hj]))
        (fun h => h v st)
      exact ⟨0 :: path, node, .left hat, hr⟩
    · obtain ⟨path, node, hat, hr⟩ := ib wf'.2 ps.2 (fun j hj => hv j (by simp [Dag.vars, hj]))
        (fun h => h v st)
      exact ⟨1 :: path, node, .right hat, hr⟩
  | ac f args ih =>
    intro wf ps hv hn
    have wf' := wf
    simp only [Dag.Wf] at wf'
    have sub : ∀ d ∈ args, ∀ i ∈ d.vars, i ∈ (Dag.ac f args).vars := fun d hd i hi => by
      rw [Dag.vars_ac]; exact List.mem_flatMap.mpr ⟨d, hd, hi⟩
    obtain ⟨a0, rest0, hargs⟩ := List.exists_cons_of_ne_nil (show args ≠ [] by intro h; simp [h] at wf')
    have hrest0 : rest0 ≠ [] := by intro h; subst h; simp [hargs] at wf'
    have whole_ac : Dag.eval δ (.ac f args) =
        .ac f (Dag.eval δ a0) (Dag.product f (rest0.map (Dag.eval δ))) := by
      rw [Dag.eval_ac, hargs, List.map_cons, Dag.product_cons _ (by simpa using hrest0)]
    have whole_sort : LhsHead th f → HasSort (Dag.eval δ (.ac f args)) ((Sig y).acSort f) := by
      have := ps; rw [whole_ac] at this ⊢; exact this.1
    rw [Dag.eval_ac] at hn
    rw [Dag.eval_ac] at whole_sort
    have psl : ∀ d ∈ args, SortedProducts (LhsHead th) (Dag.eval δ d) := by
      intro d hd
      rw [Dag.eval_ac] at ps
      revert ps
      rw [hargs, List.map_cons]
      intro ps
      exact sortedProducts_fold ps _ (List.mem_map_of_mem (hargs ▸ hd))
    by_cases factors : ∀ x ∈ @ACRepresentation.flatten (Sig y) instDecidableEqNat f
        (Dag.product f (args.map (Dag.eval δ))),
        Normal (ruleRoot th.rules) x
    · have hb : ¬ ∀ p q, ConstructorVariants.head p = .ac f →
          DHProduct.Subbag f p (Dag.product f (args.map (Dag.eval δ))) → ¬ ruleRoot th.rules p q :=
        fun h => hn ((DHProduct.subgroup_normal_iff f _).mpr ⟨factors, h⟩)
      simp only [Classical.not_forall, Classical.not_not] at hb
      obtain ⟨p, q, hp, hsub, hr⟩ := hb
      obtain ⟨e, he, κ, hκ, rfl, -⟩ := rule_inst g hr
      rcases hsub.context with whole | ⟨r, whole⟩
      · refine ⟨[], _, .here _, rootRedex_of g indexed wf rfl he hκ ?_⟩
        rw [Dag.eval_ac]; exact whole.symm
      · -- the instance is part of the product: the extended left side
        obtain ⟨k, hk, -⟩ := indexed e he
        have hkh := head_eval (g.eqs e he).lhs hk κ
        rw [hp] at hkh
        have lwf := (g.eqs e he).lhs
        cases hl : e.lhs with
        | ac f' ps =>
          rw [hl] at hk
          simp only [topKey, Option.some.injEq] at hk
          subst hk
          simp only [keyHead] at hkh
          cases hkh
          rw [hl] at lwf
          simp only [Dag.Wf] at lwf
          obtain ⟨e', he', inst⟩ := coh e he f ps hl
          have rsort : HasSort r ((Sig y).acSort f) :=
            (FinishProofs.hasSort_ac_inv (FinishProofs.hasSort_equiv whole (whole_sort ⟨e, he, ps, hl⟩))).2.2
          let n := e.sorts.size
          let ρ : Nat → Term (Sig y) := fun j => if j < n then κ j else if j = n then r else .var ⟨j, .msg⟩
          have hρ : ∀ j, HasSort (ρ j) ((e.sorts.push (y.ac.getD f .msg).toSort).getD j .msg) := by
            intro j
            simp only [ρ]
            split
            · next hj =>
              have := hκ j
              simp only [Eqn.vs] at this
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hj, Option.getD_some]
              rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at this
            · split
              · next hj =>
                subst hj
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]
                exact rsort
              · next h1 h2 =>
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]
                exact .var _
          obtain ⟨κ', hκ', each⟩ := inst.2 ρ hρ
          have e0 := each 0 (by simp [Tuple.make])
          simp only [Tuple.make_items, List.getElem_toArray, List.getElem_cons_zero,
            Array.getD_eq_getD_getElem?] at e0
          have lhs_eq : EquivB (Dag.eval ρ (.ac f (ps ++ [.var n]))) (Term.ac f (Dag.eval κ e.lhs) r) := by
            rw [Dag.eval_ac, List.map_append, List.map_singleton, Dag.eval_var]
            have hpsne : ps.map (Dag.eval ρ) ≠ [] := by
              simp only [ne_eq, List.map_eq_nil_iff]; intro h; simp [h] at lwf
            refine (Dag.product_append f hpsne (by simp)).trans ?_
            have same : ps.map (Dag.eval ρ) = ps.map (Dag.eval κ) := by
              apply List.map_congr_left
              intro d hd
              apply Dag.eval_congr
              intro j hj
              have hjn : j < n := fits e he j (by rw [hl, Dag.vars_ac]; exact List.mem_flatMap.mpr ⟨d, hd, hj⟩)
              simp [ρ, hjn]
            rw [same, hl, Dag.eval_ac]
            have : ρ n = r := by simp [ρ]
            rw [this]
            exact .refl _
          refine ⟨[], _, .here _, rootRedex_of g indexed wf rfl he' (fun j => by simpa [Eqn.vs, Tuple.make_sorts] using hκ' j) ?_⟩
          rw [Dag.eval_ac]
          exact e0.trans (lhs_eq.trans whole.symm)
        | free => rw [hl] at hk; simp only [topKey, Option.some.injEq] at hk; subst hk; cases hkh
        | comm => rw [hl] at hk; simp only [topKey, Option.some.injEq] at hk; subst hk; cases hkh
        | var => rw [hl] at hk; simp [topKey] at hk
        | atom => rw [hl] at hk; simp [topKey] at hk
    · simp only [Classical.not_forall] at factors
      obtain ⟨x, hx, hxn⟩ := factors
      obtain ⟨t, ht, hxt⟩ := mem_flatten_product f (by simp [hargs]) hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have child : ¬ Normal (ruleRoot th.rules) (Dag.eval δ a) :=
        fun h => hxn (((DHProduct.subgroup_normal_iff f _).mp h).1 x hxt)
      obtain ⟨path, node, hat, hr⟩ := ih a ha (wf'.2 a ha) (psl a ha) (fun j hj => hv j (sub a ha j hj)) child
      obtain ⟨j, m, hj⟩ := runsOf_complete ha
      exact ⟨j :: path, node, .ac hj hat, hr⟩

end TamarinAlgebra.MaudeVariants
