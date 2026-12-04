import TamarinAlgebra.Maude.Variants.MaudeVariantsSearch
import TamarinAlgebra.Maude.Unify.MaudeUnifyBridge

/-!
# What the dags of the variant generator denote

The dags of the generator of Maude's `get variants` replies
(`TamarinAlgebra.Maude.Variants.MaudeVariantsSearch`) over the signature `Sig y` denote terms of that
signature (`Dag.eval`): a slot takes the value a valuation gives it. This
module proves what the checked answers of the generator's matcher mean
(`Theory.checked`): a checked yes of the subsumption test of tuples is an
instance relation modulo AC and C that respects sorts (`Tuple.Inst`), a
checked yes of the reducibility test is a redex, and the reductions of the
generator follow rewrite steps of its equations. A no is never used here.
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-! ### Instantiation, renaming and Maude's normal form -/

private theorem map_attach_val {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun (x : {a // a ∈ l}) => f x.val) = l.map f := by
  simp

theorem eval_subst (ρ : Nat → Term (Sig y)) (θ : Nat → D y) (d : D y) :
    Dag.eval ρ (subst θ d) = Dag.eval (fun i => Dag.eval ρ (θ i)) d := by
  induction d using Dag.induct' with
  | var i => simp [subst, Dag.eval_var]
  | atom a => simp [subst, Dag.eval_atom]
  | free f args ih =>
    rw [subst]
    simp only [map_attach_val args (subst θ)]
    rw [Dag.eval_free, Dag.eval_free, List.map_map]
    have same : args.map (Dag.eval ρ ∘ subst θ) = args.map (Dag.eval fun i => Dag.eval ρ (θ i)) :=
      List.map_congr_left fun d hd => ih d hd
    rw [same]
  | comm f a b ia ib => rw [subst, Dag.eval_comm, Dag.eval_comm, ia, ib]
  | ac f args ih =>
    rw [subst]
    simp only [map_attach_val args (subst θ)]
    rw [Dag.eval_ac, Dag.eval_ac, List.map_map]
    have same : args.map (Dag.eval ρ ∘ subst θ) = args.map (Dag.eval fun i => Dag.eval ρ (θ i)) :=
      List.map_congr_left fun d hd => ih d hd
    rw [same]

theorem eval_rename (ρ : Nat → Term (Sig y)) (θ : Nat → Nat) (d : D y) :
    Dag.eval ρ (rename θ d) = Dag.eval (fun i => ρ (θ i)) d := by
  induction d using Dag.induct' with
  | var i => simp [rename, Dag.eval_var]
  | atom a => simp [rename, Dag.eval_atom]
  | free f args ih =>
    rw [rename]
    simp only [map_attach_val args (rename θ)]
    rw [Dag.eval_free, Dag.eval_free, List.map_map]
    have same : args.map (Dag.eval ρ ∘ rename θ) = args.map (Dag.eval fun i => ρ (θ i)) :=
      List.map_congr_left fun d hd => ih d hd
    rw [same]
  | comm f a b ia ib => rw [rename, Dag.eval_comm, Dag.eval_comm, ia, ib]
  | ac f args ih =>
    rw [rename]
    simp only [map_attach_val args (rename θ)]
    rw [Dag.eval_ac, Dag.eval_ac, List.map_map]
    have same : args.map (Dag.eval ρ ∘ rename θ) = args.map (Dag.eval fun i => ρ (θ i)) :=
      List.map_congr_left fun d hd => ih d hd
    rw [same]

/-- Free nodes whose arguments denote equal terms modulo B denote equal terms. -/
theorem free_equiv {f : (Sig y).FreeSym} {xs ys : List (Term (Sig y))} (len : xs.length = ys.length)
    (each : ∀ i (hx : i < xs.length) (hy : i < ys.length), EquivB xs[i] ys[i]) :
    EquivB (.free f fun i => xs.getD i.val Dag.dflt) (.free f fun i => ys.getD i.val Dag.dflt) := by
  apply EquivB.free
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i.val < xs.length
  · rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h)]
    exact each _ h (len ▸ h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_eq_none (len ▸ Nat.le_of_not_lt h)]
    exact .refl _

/-- Two lists related entry by entry. -/
inductive Both {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Both R [] []
  | cons {a b as bs} : R a b → Both R as bs → Both R (a :: as) (b :: bs)

theorem Both.length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Both R xs ys) :
    xs.length = ys.length := by
  induction h <;> simp_all

theorem Both.get {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Both R xs ys) :
    ∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i] := by
  induction h with
  | nil => intro i hx; simp at hx
  | cons hab _ ih =>
    intro i hx hy
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simpa using hx) (by simpa using hy)

theorem Both.map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (hs : ∀ a b, R a b → S (f a) (g b)) {xs : List α} {ys : List β} (h : Both R xs ys) :
    Both S (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hs _ _ hab) ih

/-- Products of lists related elementwise modulo B are equal modulo B. -/
theorem product_both (f : (Sig y).ACSym) {xs ys : List (Term (Sig y))}
    (h : Both EquivB xs ys) : EquivB (Dag.product f xs) (Dag.product f ys) := by
  induction h with
  | nil => exact .refl _
  | @cons a b as bs hab rest ih =>
    cases rest with
    | nil => exact hab
    | cons hcd rest' =>
      rw [Dag.product_cons _ (List.cons_ne_nil _ _), Dag.product_cons _ (List.cons_ne_nil _ _)]
      exact .ac_congr f hab ih

theorem eval_norm (r : Ranks (Sig y)) (so : Nat → Option SortId) (ρ : Nat → Term (Sig y)) (d : D y) :
    EquivB (Dag.eval ρ (norm r so d)) (Dag.eval ρ d) := by
  induction d using Dag.induct' with
  | var i => simp only [norm]; exact .refl _
  | atom a => simp only [norm]; exact .refl _
  | free f args ih =>
    rw [norm]
    simp only [map_attach_val args (norm r so)]
    rw [Dag.eval_free, Dag.eval_free, List.map_map]
    apply free_equiv (by simp)
    intro i hx hy
    simp only [List.getElem_map, Function.comp]
    exact ih _ (List.getElem_mem _)
  | comm f a b ia ib =>
    rw [norm]
    exact (Dag.eval_mkComm r so ρ f _ _).trans (by rw [Dag.eval_comm, Dag.eval_comm]; exact .comm_congr f ia ib)
  | ac f args ih =>
    rw [norm]
    simp only [map_attach_val args (norm r so)]
    refine (Dag.eval_normAC r so ρ f _).trans ?_
    rw [Dag.eval_ac, Dag.eval_ac, List.map_map]
    exact Dag.product_map_congr f args _ _ fun d hd => ih d hd

/-! ### Sorts -/

/-- The input sorts of a free symbol whose output is a sort are sorts. Only
the fact wrappers have the sort `TOP`, as input and output. -/
def Syms.Sorted (y : Syms) : Prop :=
  ∀ f T, (y.free.getD f (#[], .msg)).2 = MS.ofSort T →
    ∀ i (h : i < (y.free.getD f (#[], .msg)).1.size), ∃ U, (y.free.getD f (#[], .msg)).1[i] = MS.ofSort U

theorem MS.toSort_ofSort (S : SortId) : (MS.ofSort S).toSort = S := by cases S <;> rfl

theorem MS.ofSort_inj {S T : SortId} (h : MS.ofSort S = MS.ofSort T) : S = T := by
  cases S <;> cases T <;> first | rfl | cases h

theorem MS.le_ofSort {a : MS} {S : SortId} (h : a.le (MS.ofSort S) = true) :
    ∃ T, a = MS.ofSort T ∧ Subsort T S := by
  cases a <;> cases S <;> simp [MS.le, MS.ofSort] at h
  all_goals first
    | exact ⟨.pub, rfl, .refl _⟩ | exact ⟨.fresh, rfl, .refl _⟩ | exact ⟨.msg, rfl, .refl _⟩
    | exact ⟨.node, rfl, .refl _⟩ | exact ⟨.nat, rfl, .refl _⟩
    | exact ⟨.pub, rfl, .pub_msg⟩ | exact ⟨.fresh, rfl, .fresh_msg⟩ | exact ⟨.nat, rfl, .nat_msg⟩

theorem MS.kind_ne_ofSort (S : SortId) : MS.kind ≠ MS.ofSort S := by cases S <;> simp [MS.ofSort]

theorem argsFit_spec {vs : Nat → SortId} :
    ∀ (args : List (D y)) (ss : List MS), argsFit vs args ss = true →
      args.length = ss.length ∧ ∀ i (ha : i < args.length) (hs : i < ss.length), (msortW vs args[i]).le ss[i] = true
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: as, s :: ss, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    obtain ⟨len, each⟩ := argsFit_spec as ss h.2
    refine ⟨by simp [len], fun i ha hs => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact each i (by simpa using ha) (by simpa using hs)
  | [], _ :: _, h | _ :: _, [], h => by simp [argsFit] at h

theorem allFit_spec {vs : Nat → SortId} {c : MS} :
    ∀ (args : List (D y)), allFit vs args c = true → ∀ a ∈ args, (msortW vs a).le c = true
  | [], _ => fun _ h => absurd h (List.not_mem_nil)
  | a :: as, h => by
    simp only [allFit, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact allFit_spec as h.2 b hb

theorem hasSort_product (f : (Sig y).ACSym) {S : SortId} (hS : (Sig y).acSort f = S) :
    ∀ (ts : List (Term (Sig y))), ts ≠ [] → (∀ t ∈ ts, HasSort t S) → HasSort (Dag.product f ts) S
  | [], h, _ => absurd rfl h
  | [t], _, each => each t (by simp)
  | t :: u :: us, _, each => by
    rw [Dag.product_cons_cons]
    have := HasSort.ac (sig := Sig y) f t (Dag.product f (u :: us)) (hS ▸ each t (by simp))
      (hS ▸ hasSort_product f hS (u :: us) (List.cons_ne_nil _ _) fun v hv => each v (List.mem_cons_of_mem _ hv))
    exact hS ▸ this

/-- A dag whose checked sort is a sort has that sort, when the slots have
theirs. -/
theorem msortW_sound (hy : y.Sorted) {vs : Nat → SortId} {ρ : Nat → Term (Sig y)}
    (hρ : ∀ i, HasSort (ρ i) (vs i)) (d : D y) :
    ∀ S, msortW vs d = MS.ofSort S → HasSort (Dag.eval ρ d) S := by
  induction d using Dag.induct' with
  | var i =>
    intro S h
    rw [msortW] at h
    rw [Dag.eval_var, ← MS.ofSort_inj h]
    exact hρ i
  | atom a =>
    intro S h
    rw [msortW] at h
    rw [Dag.eval_atom, ← MS.ofSort_inj h]
    exact .atom a
  | free f args ih =>
    intro S h
    rw [msortW] at h
    split at h
    · next fit =>
      obtain ⟨len, each⟩ := argsFit_spec args _ fit
      rw [Dag.eval_free]
      have out : (Sig y).outputSort f = S := by
        change (y.free.getD f (#[], .msg)).2.toSort = S
        rw [h, MS.toSort_ofSort]
      rw [← out]
      apply HasSort.free
      intro i
      have hi : i.val < args.length := by
        have : i.val < (Sig y).arity f := i.isLt
        change i.val < (y.free.getD f (#[], .msg)).1.size at this
        rw [len]; simpa using this
      have hs : i.val < (y.free.getD f (#[], .msg)).1.toList.length := by simpa using i.isLt
      rw [Dag.getD_map_eval ρ args i.val hi]
      obtain ⟨U, hU⟩ := hy f S h i.val (by simpa using hs)
      have le := each i.val hi hs
      simp only [Array.getElem_toList] at le
      rw [hU] at le
      obtain ⟨T, hT, sub⟩ := MS.le_ofSort le
      have input : (Sig y).inputSort f i = U := by
        change ((y.free.getD f (#[], .msg)).1.getD i.val .msg).toSort = U
        have hlt : i.val < (y.free.getD f (#[], .msg)).1.size := by simpa using hs
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some, hU,
          MS.toSort_ofSort]
      rw [input]
      exact .widen (ih _ (List.getElem_mem hi) T hT) sub
    · exact absurd h (MS.kind_ne_ofSort S)
  | comm f a b ia ib =>
    intro S h
    dsimp only [msortW] at h
    split at h
    · next fit =>
      simp only [Bool.and_eq_true] at fit
      rw [h] at fit
      obtain ⟨Ta, ha, sa⟩ := MS.le_ofSort fit.1
      obtain ⟨Tb, hb, sb⟩ := MS.le_ofSort fit.2
      rw [Dag.eval_comm]
      have sort : (Sig y).cSort f = S := by
        change (y.comm.getD f .msg).toSort = S
        rw [h, MS.toSort_ofSort]
      rw [← sort]
      exact .comm f _ _ (sort ▸ .widen (ia Ta ha) sa) (sort ▸ .widen (ib Tb hb) sb)
    · exact absurd h (MS.kind_ne_ofSort S)
  | ac f args ih =>
    intro S h
    dsimp only [msortW] at h
    split at h
    · next fit =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at fit
      have each := allFit_spec args fit.2
      rw [h] at each
      have sort : (Sig y).acSort f = S := by
        change (y.ac.getD f .msg).toSort = S
        rw [h, MS.toSort_ofSort]
      rw [Dag.eval_ac]
      apply hasSort_product f sort
      · simpa using fit.1
      · intro t ht
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
        obtain ⟨T, hT, sub⟩ := MS.le_ofSort (each d hd)
        exact .widen (ih d hd T hT) sub
    · exact absurd h (MS.kind_ne_ofSort S)

/-! ### Checked instances -/

/-- The valuation of a pattern's slots that an assignment gives, its dags
read under `ρ`; an unassigned slot `i` is the variable `⟨i, ps i⟩`. -/
def Sb.val (σ : Sb y) (ρ : Nat → Term (Sig y)) (ps : Nat → SortId) (i : Nat) : Term (Sig y) :=
  match σ.getD i none with
  | some b => Dag.eval ρ b
  | none => .var ⟨i, ps i⟩

/-- What a factor denotes: a pattern under `κ`, a dag of the subject under `ρ`. -/
def Part.eval (κ ρ : Nat → Term (Sig y)) : Part y → Term (Sig y)
  | .pat p => Dag.eval κ p
  | .dag d => Dag.eval ρ d

theorem product_single (f : (Sig y).ACSym) (t : Term (Sig y)) : Dag.product f [t] = t := rfl

/-- Splicing nonempty lists whose products are the entries leaves the product
of a list equal modulo B. -/
theorem product_flatMap (f : (Sig y).ACSym) {α : Type} (g : α → List (Term (Sig y))) (h : α → Term (Sig y)) :
    ∀ (l : List α), (∀ x ∈ l, g x ≠ [] ∧ EquivB (Dag.product f (g x)) (h x)) →
      EquivB (Dag.product f (l.flatMap g)) (Dag.product f (l.map h))
  | [], _ => .refl _
  | [x], each => by simpa [product_single] using (each x (by simp)).2
  | x :: x' :: xs, each => by
    have hx := each x (by simp)
    have rest := product_flatMap f g h (x' :: xs) fun z hz => each z (List.mem_cons_of_mem _ hz)
    have ne : (x' :: xs).flatMap g ≠ [] := by
      intro e
      rw [List.flatMap_eq_nil_iff] at e
      exact (each x' (by simp)).1 (e x' (by simp))
    rw [List.flatMap_cons, List.map_cons, Dag.product_cons _ (by simp)]
    exact (Dag.product_append f hx.1 ne).trans (.ac_congr f hx.2 rest)

theorem partOf_sound (σ : Sb y) (ρ : Nat → Term (Sig y)) (ps : Nat → SortId) (f : Nat) (p : D y) :
    ((partOf σ f p).map (Part.eval (σ.val ρ ps) ρ)) ≠ [] ∧
      EquivB (Dag.product f ((partOf σ f p).map (Part.eval (σ.val ρ ps) ρ))) (Dag.eval (σ.val ρ ps) p) := by
  have single (q : Part y) (h : EquivB (q.eval (σ.val ρ ps) ρ) (Dag.eval (σ.val ρ ps) p)) :
      ([q].map (Part.eval (σ.val ρ ps) ρ)) ≠ [] ∧
        EquivB (Dag.product f ([q].map (Part.eval (σ.val ρ ps) ρ))) (Dag.eval (σ.val ρ ps) p) :=
    ⟨by simp, by simpa [product_single] using h⟩
  cases p with
  | var i =>
    have val : Dag.eval (σ.val ρ ps) (.var i) = σ.val ρ ps i := Dag.eval_var _ _
    cases hσ : σ.getD i none with
    | none =>
      simp only [partOf, hσ]
      exact single _ (.refl _)
    | some b =>
      have vb : σ.val ρ ps i = Dag.eval ρ b := by simp [Sb.val, hσ]
      cases b with
      | ac h bs =>
        by_cases c : h = f ∧ bs ≠ []
        · obtain ⟨rfl, ne⟩ := c
          have pick : partOf σ h (.var i) = bs.map Part.dag := by
            simp [partOf, hσ, ne]
          rw [pick, List.map_map]
          refine ⟨by simpa using ne, ?_⟩
          rw [val, vb, Dag.eval_ac]
          exact .refl _
        · have pick : partOf σ f (.var i) = [Part.dag (.ac h bs)] := by
            simp only [partOf, hσ]
            split
            · next e =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at e
              exact absurd e c
            · rfl
          rw [pick]
          exact single _ (by rw [val, vb]; exact .refl _)
      | var j => simp only [partOf, hσ]; exact single _ (by rw [val, vb]; exact .refl _)
      | atom a => simp only [partOf, hσ]; exact single _ (by rw [val, vb]; exact .refl _)
      | free g args => simp only [partOf, hσ]; exact single _ (by rw [val, vb]; exact .refl _)
      | comm g a b => simp only [partOf, hσ]; exact single _ (by rw [val, vb]; exact .refl _)
  | atom a => exact single _ (.refl _)
  | free g args => exact single _ (.refl _)
  | comm g a b => exact single _ (.refl _)
  | ac g args => exact single _ (.refl _)

/-- What the comparisons of `instEq` establish, for every amount of fuel. -/
theorem instEq_sound (σ : Sb y) (ρ : Nat → Term (Sig y)) (ps : Nat → SortId) (n : Nat) :
    (∀ p t, instEq σ n p t = true → EquivB (Dag.eval (σ.val ρ ps) p) (Dag.eval ρ t)) ∧
    (∀ qs ts, instEqs σ n qs ts = true →
      Both (fun p t => EquivB (Dag.eval (σ.val ρ ps) p) (Dag.eval ρ t)) qs ts) ∧
    (∀ qs ts, partsEq σ n qs ts = true → ∃ ts', ts'.Perm ts ∧
      Both (fun q t => EquivB (q.eval (σ.val ρ ps) ρ) (Dag.eval ρ t)) qs ts') ∧
    (∀ q ts rest, takeEq σ n q ts = some rest → ∃ t, (t :: rest).Perm ts ∧
      EquivB (q.eval (σ.val ρ ps) ρ) (Dag.eval ρ t)) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_⟩ <;>
      simp [instEq, instEqs, partsEq, takeEq] at h
  | succ n ih =>
    obtain ⟨hE, hEs, hP, hT⟩ := ih
    refine ⟨fun p t h => ?_, fun qs ts h => ?_, fun qs ts h => ?_, fun q ts rest h => ?_⟩
    · cases p with
      | var i =>
        simp only [instEq] at h
        rw [Dag.eval_var]
        unfold Sb.val
        split at h
        · next b hb =>
          rw [hb]
          rw [(Dag.beq_iff b t).mp h]
          exact .refl _
        · cases h
      | atom a =>
        cases t <;> simp [instEq] at h
        subst h
        rw [Dag.eval_atom, Dag.eval_atom]
        exact .refl _
      | free f args =>
        cases t with
        | free g ts =>
          simp only [instEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          have both := (hEs _ _ h).map (f := Dag.eval (σ.val ρ ps)) (g := Dag.eval ρ) (fun _ _ e => e)
          rw [Dag.eval_free, Dag.eval_free]
          exact free_equiv both.length fun i hx hy => both.get i hx hy
        | _ => simp [instEq] at h
      | comm f a b =>
        cases t with
        | comm g c d =>
          simp only [instEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          obtain ⟨rfl, h⟩ := h
          rw [Dag.eval_comm, Dag.eval_comm]
          rcases h with ⟨ac, bd⟩ | ⟨ad, bc⟩
          · exact .comm_congr f (hE _ _ ac) (hE _ _ bd)
          · exact (EquivB.comm_congr f (hE _ _ ad) (hE _ _ bc)).trans (.comm_swap f _ _)
        | _ => simp [instEq] at h
      | ac f args =>
        cases t with
        | ac g ts =>
          simp only [instEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨ts', perm, both⟩ := hP _ _ h
          rw [Dag.eval_ac, Dag.eval_ac]
          have spliced := product_flatMap f (fun p => (partOf σ f p).map (Part.eval (σ.val ρ ps) ρ))
            (Dag.eval (σ.val ρ ps)) args fun p _ => partOf_sound σ ρ ps f p
          rw [← List.map_flatMap] at spliced
          exact spliced.symm.trans ((product_both f (both.map (f := Part.eval (σ.val ρ ps) ρ)
            (g := Dag.eval ρ) (fun _ _ e => e))).trans (Dag.product_perm f (perm.map _)))
        | _ => simp [instEq] at h
    · cases qs with
      | nil =>
        cases ts with
        | nil => exact .nil
        | cons => simp [instEqs] at h
      | cons q qs =>
        cases ts with
        | nil => simp [instEqs] at h
        | cons t ts =>
          simp only [instEqs, Bool.and_eq_true] at h
          exact .cons (hE _ _ h.1) (hEs _ _ h.2)
    · cases qs with
      | nil =>
        simp only [partsEq, List.isEmpty_iff] at h
        subst h
        exact ⟨[], .nil, .nil⟩
      | cons q qs =>
        simp only [partsEq] at h
        split at h
        · next rest hr =>
          obtain ⟨t, perm, ht⟩ := hT _ _ _ hr
          obtain ⟨ts', perm', both⟩ := hP _ _ h
          exact ⟨t :: ts', (perm'.cons t).trans perm, .cons ht both⟩
        · cases h
    · cases ts with
      | nil => simp [takeEq] at h
      | cons t ts =>
        have later (h' : (takeEq σ n q ts).map (t :: ·) = some rest) :
            ∃ u, (u :: rest).Perm (t :: ts) ∧ EquivB (q.eval (σ.val ρ ps) ρ) (Dag.eval ρ u) := by
          obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h'
          obtain ⟨u, perm, hu⟩ := hT _ _ _ hr
          exact ⟨u, (List.Perm.swap t u rest').trans (perm.cons t), hu⟩
        cases q with
        | pat p =>
          by_cases c : instEq σ n p t = true
          · simp only [takeEq, c, ite_true, Option.some.injEq] at h
            subst h
            exact ⟨t, .refl _, hE _ _ c⟩
          · simp only [takeEq, c, Bool.false_eq_true, ite_false] at h
            exact later h
        | dag d =>
          by_cases c : Dag.beq d t = true
          · simp only [takeEq, c, ite_true, Option.some.injEq] at h
            subst h
            refine ⟨t, .refl _, ?_⟩
            simp only [Part.eval]
            rw [(Dag.beq_iff d t).mp c]
            exact .refl _
          · simp only [takeEq, c, Bool.false_eq_true, ite_false] at h
            exact later h

/-- The test `fitsAll` folds: a conjunction over the slots, with their index. -/
private theorem foldl_fits (P : Nat → Option (D y) → Bool) :
    ∀ (l : List (Option (D y))) (ok : Bool) (k : Nat),
      (l.foldl (fun (ok, i) o => (ok && P i o, i + 1)) (ok, k)).1 = true →
        ok = true ∧ ∀ j (hj : j < l.length), P (k + j) l[j] = true
  | [], ok, k, h => ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | o :: l, ok, k, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨both, rest⟩ := foldl_fits P l _ _ h
    simp only [Bool.and_eq_true] at both
    refine ⟨both.1, fun j hj => ?_⟩
    cases j with
    | zero => simpa using both.2
    | succ j =>
      have := rest j (by simpa using hj)
      rw [show k + (j + 1) = k + 1 + j by omega]
      exact this

theorem fitsAll_spec {c : MC} {σ : Sb y} (h : fitsAll c σ = true) :
    ∀ i b, σ.getD i none = some b → fitsW c i b = true := by
  intro i b hb
  unfold fitsAll at h
  rw [← Array.foldl_toList] at h
  have each := (foldl_fits (fun i o => match o with
    | some b => fitsW c i b
    | none => true) σ.toList true 0 h).2
  by_cases hi : i < σ.size
  · have at_i := each i (by simpa using hi)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hb
    simp only [Nat.zero_add, Array.getElem_toList, hb] at at_i
    exact at_i
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hb
    cases hb

/-- The valuation of an assignment whose dags fit the sorts of their slots
respects the sorts of the pattern's slots. -/
theorem Sb.val_sorted (hy : y.Sorted) {c : MC} {σ : Sb y} (fit : ∀ i b, σ.getD i none = some b → fitsW c i b = true)
    {ρ : Nat → Term (Sig y)} (hρ : ∀ j, HasSort (ρ j) (c.ssort j)) (i : Nat) :
    HasSort (σ.val ρ c.psort i) (c.psort i) := by
  unfold Sb.val
  split
  · next b hb =>
    obtain ⟨T, hT, sub⟩ := MS.le_ofSort (fit i b hb)
    exact .widen (msortW_sound hy hρ b T hT) sub
  · exact .var _

theorem instIs_sound {r : Ranks (Sig y)} {so : Nat → Option SortId} {σ : Sb y} {p t : D y}
    (h : instIs r so σ p t = true) (ρ : Nat → Term (Sig y)) (ps : Nat → SortId) :
    EquivB (Dag.eval (σ.val ρ ps) p) (Dag.eval ρ t) := by
  unfold instIs at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with eq | ⟨bound, same⟩
  · exact (instEq_sound σ ρ ps _).1 p t eq
  · rw [← (Dag.beq_iff _ t).mp same]
    refine EquivB.symm ((eval_norm r so ρ _).trans ?_)
    rw [instOf, eval_subst]
    rw [Dag.allVars_eq, List.all_eq_true] at bound
    rw [Dag.eval_congr p fun i hi => ?_]
    · exact .refl _
    · have hb := bound i hi
      unfold Sb.val
      cases hσ : σ.getD i none with
      | none => rw [hσ] at hb; cases hb
      | some b => rfl

theorem checkFrom_spec {r : Ranks (Sig y)} {so : Nat → Option SortId} {σ : Sb y} {ps ts : Array (D y)} :
    ∀ k i, ps.size - i = k → checkFrom r so σ ps ts i = true →
      ∀ j, i ≤ j → (hj : j < ps.size) → instIs r so σ ps[j] (ts.getD j (.var 0)) = true := by
  intro k
  induction k with
  | zero =>
    intro i hk _ j hij hj
    omega
  | succ k ih =>
    intro i hk h j hij hj
    rw [checkFrom] at h
    split at h
    · next hi =>
      simp only [Bool.and_eq_true] at h
      by_cases same : j = i
      · subst same; exact h.1
      · exact ih (i + 1) (by omega) h.2 j (by omega) hj
    · omega

/-- A checked assignment gives an instance: the patterns under the valuation
it gives are the subjects modulo AC and C, and the valuation respects the
sorts of the pattern's slots. -/
theorem checkInst_sound (hy : y.Sorted) {r : Ranks (Sig y)} {so : Nat → Option SortId} {c : MC} {σ : Sb y}
    {ps ts : Array (D y)} (h : checkInst r so c σ ps ts = true) {ρ : Nat → Term (Sig y)}
    (hρ : ∀ j, HasSort (ρ j) (c.ssort j)) :
    ps.size = ts.size ∧ (∀ i, HasSort (σ.val ρ c.psort i) (c.psort i)) ∧
      ∀ i (hi : i < ps.size), EquivB (Dag.eval (σ.val ρ c.psort) ps[i]) (Dag.eval ρ (ts.getD i (.var 0))) := by
  unfold checkInst at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨size, fits⟩, from0⟩ := h
  exact ⟨size, Sb.val_sorted hy (fitsAll_spec fits) hρ,
    fun i hi => instIs_sound (checkFrom_spec _ 0 rfl from0 i (Nat.zero_le _) hi) ρ c.psort⟩

/-- `b` is an instance of `a`: under every valuation of the slots of `b` that
respects their sorts, a valuation of the slots of `a` that respects theirs
makes every component of `a` the component of `b`, modulo AC and C. -/
def Tuple.Inst (a b : Tuple y) : Prop :=
  a.items.size = b.items.size ∧ ∀ ρ : Nat → Term (Sig y), (∀ j, HasSort (ρ j) (b.sorts.getD j .msg)) →
    ∃ κ : Nat → Term (Sig y), (∀ j, HasSort (κ j) (a.sorts.getD j .msg)) ∧
      ∀ i (hi : i < a.items.size), EquivB (Dag.eval κ a.items[i]) (Dag.eval ρ (b.items.getD i (.var 0)))

theorem Tuple.Inst.refl (a : Tuple y) : a.Inst a :=
  ⟨rfl, fun ρ hρ => ⟨ρ, hρ, fun i hi => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact .refl _⟩⟩

theorem Tuple.Inst.trans {a b c : Tuple y} (ab : a.Inst b) (bc : b.Inst c) : a.Inst c := by
  refine ⟨ab.1.trans bc.1, fun ρ hρ => ?_⟩
  obtain ⟨κ, hκ, eqb⟩ := bc.2 ρ hρ
  obtain ⟨μ, hμ, eqa⟩ := ab.2 κ hκ
  refine ⟨μ, hμ, fun i hi => (eqa i hi).trans ?_⟩
  have hb : i < b.items.size := ab.1 ▸ hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
  exact eqb i hb

theorem Tuple.subsumesChecked_sound [Interrupt] (hy : y.Sorted) {r : Ranks (Sig y)} {a b : Tuple y}
    (h : a.subsumesChecked r b = true) : a.Inst b := by
  unfold Tuple.subsumesChecked at h
  split at h
  · next σ _ =>
    refine ⟨(checkInst_sound hy h (ρ := fun j => .var ⟨j, b.sorts.getD j .msg⟩) (fun j => .var _)).1,
      fun ρ hρ => ?_⟩
    obtain ⟨_, sorted, each⟩ := checkInst_sound hy h (ρ := ρ) hρ
    exact ⟨_, sorted, each⟩
  · cases h

/-! ### The equations and their rewrite steps -/

/-- Slot `i` as the variable `⟨i, vs i⟩`. -/
def slotVar (vs : Nat → SortId) (i : Nat) : Term (Sig y) := .var ⟨i, vs i⟩

/-- The sorts of an equation's slots. -/
def Eqn.vs (e : Eqn y) (i : Nat) : SortId := e.sorts.getD i .msg

/-- An equation as a rewrite rule over the variables `⟨i, e.vs i⟩`. -/
def Eqn.rule (e : Eqn y) : Equation (Sig y) := ⟨Dag.eval (slotVar e.vs) e.lhs, Dag.eval (slotVar e.vs) e.rhs⟩

/-- The rewrite rules of the theory. -/
def Theory.rules (th : Theory y) : List (Equation (Sig y)) := th.eqs.toList.map Eqn.rule

/-- What the proofs ask of an equation: well-formed sides, and the slots of
the right side among those of the left. -/
structure Eqn.Good (e : Eqn y) : Prop where
  lhs : e.lhs.Wf
  rhs : e.rhs.Wf
  bound : ∀ j ∈ e.rhs.vars, j ∈ e.lhs.vars

/-- The theories the proofs speak of: the answers of the matcher are checked,
the equations are good, the equations of a top symbol are among the
equations, and the sorts of the symbols respect the sort structure. -/
structure Theory.Good (th : Theory y) : Prop where
  checked : th.checked = true
  eqs : ∀ e ∈ th.eqs, e.Good
  at_mem : ∀ k, ∀ e ∈ th.at k, e ∈ th.eqs
  sorted : y.Sorted

/-- The substitution that gives the variable `⟨j, vs j⟩` of each listed slot `j`
the value `κ j`. -/
def slotSubst (vs : Nat → SortId) (κ : Nat → Term (Sig y)) (hκ : ∀ j, HasSort (κ j) (vs j))
    (slots : List Nat) : Substitution (Sig y) where
  image v := if v ∈ slots.map (fun j => (⟨j, vs j⟩ : Variable)) then κ v.id else .var v
  support := slots.map fun j => (⟨j, vs j⟩ : Variable)
  outside v h := by simp only [h, ite_false]
  sorted v := by
    split
    · next h =>
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact hκ j
    · exact .var v

theorem slotSubst_eval {vs : Nat → SortId} {κ : Nat → Term (Sig y)} {hκ : ∀ j, HasSort (κ j) (vs j)}
    {slots : List Nat} {d : D y} (hd : d.Wf) (within : ∀ j ∈ d.vars, j ∈ slots) :
    (Dag.eval (slotVar vs) d).subst (slotSubst vs κ hκ slots).image = Dag.eval κ d := by
  rw [Dag.eval_subst _ _ d hd]
  apply Dag.eval_congr
  intro j hj
  simp only [slotVar, Term.subst, slotSubst, List.mem_map.mpr ⟨j, within j hj, rfl⟩, ite_true]

/-- An instance of a good equation of the theory by a valuation of its slots
that respects their sorts is a root rewrite step. -/
theorem eqn_root {th : Theory y} {e : Eqn y} (he : e ∈ th.eqs) (good : e.Good) {κ : Nat → Term (Sig y)}
    (hκ : ∀ j, HasSort (κ j) (e.vs j)) :
    ruleRoot th.rules (Dag.eval κ e.lhs) (Dag.eval κ e.rhs) := by
  refine ⟨e.rule, List.mem_map_of_mem (by simpa using he), slotSubst e.vs κ hκ (e.lhs.vars ++ e.rhs.vars), ?_, ?_⟩
  · exact (slotSubst_eval good.lhs fun j hj => List.mem_append_left _ hj).symm
  · exact (slotSubst_eval good.rhs fun j hj => List.mem_append_right _ hj).symm

/-- The instance of a left side that a match at the top found. -/
def topRes (e : Eqn y) (σ : Sb y) (rest : List (D y)) (t : D y) : D y :=
  match rest, t with
  | [], _ => instOf σ e.rhs
  | _ :: _, .ac f _ => .ac f (instOf σ e.rhs :: rest)
  | _, _ => instOf σ e.rhs

/-- A checked match at the top of `t` is a rewrite step of the theory, to the
instance of the right side with the arguments left over. -/
theorem top_step [Interrupt] {th : Theory y} (g : th.Good) {e : Eqn y} (he : e ∈ th.eqs) {vs : Nat → SortId}
    {σ : Sb y} {rest : List (D y)} {t : D y} (h : topIs th vs e σ rest t = true)
    {ρ : Nat → Term (Sig y)} (hρ : ∀ j, HasSort (ρ j) (vs j)) :
    StepModulo (ruleRoot th.rules) (Dag.eval ρ t) (Dag.eval ρ (topRes e σ rest t)) := by
  have good := g.eqs e he
  unfold topIs at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨fit, same⟩ := h
  rw [Dag.allVars_eq, List.all_eq_true] at fit
  have bound (j) (hj : j ∈ e.lhs.vars) : ∃ b, σ.getD j none = some b ∧ fitsW (e.mc vs) j b = true := by
    have := fit j hj
    split at this
    · next b hb => exact ⟨b, hb, this⟩
    · cases this
  let κ := fun j => if j ∈ e.lhs.vars then σ.val ρ e.vs j else .var ⟨j, e.vs j⟩
  have hκ (j) : HasSort (κ j) (e.vs j) := by
    simp only [κ]
    split
    · next hj =>
      obtain ⟨b, hb, hf⟩ := bound j hj
      obtain ⟨T, hT, sub⟩ := MS.le_ofSort hf
      simp only [Sb.val, hb]
      exact .widen (msortW_sound g.sorted hρ b T hT) sub
    · exact .var _
  have inst (d : D y) (within : ∀ j ∈ d.vars, j ∈ e.lhs.vars) :
      Dag.eval ρ (instOf σ d) = Dag.eval κ d := by
    rw [instOf, eval_subst]
    apply Dag.eval_congr
    intro j hj
    obtain ⟨b, hb, _⟩ := bound j (within j hj)
    simp only [κ, within j hj, ite_true, Sb.val, hb, Option.getD_some]
  have lhs := inst e.lhs fun _ h => h
  have rhs := inst e.rhs good.bound
  have root := eqn_root he good hκ
  have matched : EquivB (Dag.eval ρ (topInst e σ rest t)) (Dag.eval ρ t) := by
    rcases same with eq | eq
    · rw [(Dag.beq_iff _ t).mp eq]; exact .refl _
    · have e2 := (Dag.beq_iff _ t).mp eq
      exact (eval_norm _ _ ρ _).symm.trans (by rw [e2]; exact .refl _)
  have plain (hi : topInst e σ rest t = instOf σ e.lhs) (hr : topRes e σ rest t = instOf σ e.rhs) :
      StepModulo (ruleRoot th.rules) (Dag.eval ρ t) (Dag.eval ρ (topRes e σ rest t)) := by
    rw [hi, lhs] at matched
    rw [hr, rhs]
    exact ⟨_, _, matched.symm, .root root, .refl _⟩
  cases rest with
  | nil => exact plain rfl rfl
  | cons r rs =>
    cases t with
    | ac f ts =>
      have hi : topInst e σ (r :: rs) (.ac f ts) = .ac f (instOf σ e.lhs :: r :: rs) := rfl
      have hr : topRes e σ (r :: rs) (.ac f ts) = .ac f (instOf σ e.rhs :: r :: rs) := rfl
      rw [hi, Dag.eval_ac, List.map_cons, Dag.product_cons _ (by simp), lhs] at matched
      rw [hr, Dag.eval_ac ρ f (instOf σ e.rhs :: r :: rs), List.map_cons, Dag.product_cons _ (by simp), rhs]
      exact ⟨_, _, matched.symm, .ac_left f _ (.root root), .refl _⟩
    | var => exact plain rfl rfl
    | atom => exact plain rfl rfl
    | free => exact plain rfl rfl
    | comm => exact plain rfl rfl

theorem rewriteTop_sound [Interrupt] {th : Theory y} (g : th.Good) {vs : Nat → SortId} {t u : D y}
    (h : rewriteTop th vs t = some u) {ρ : Nat → Term (Sig y)} (hρ : ∀ j, HasSort (ρ j) (vs j)) :
    StepModulo (ruleRoot th.rules) (Dag.eval ρ t) (Dag.eval ρ u) := by
  unfold rewriteTop at h
  obtain ⟨e, he, found⟩ := Array.exists_of_findSome?_eq_some h
  obtain ⟨⟨σ, rest⟩, hm, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨_, hc⟩ := Option.filter_eq_some_iff.mp hm
  simp only [checkTop, g.checked, Bool.not_true, Bool.false_or] at hc
  obtain ⟨a, b, ha, hs, hb⟩ := top_step g (g.at_mem _ e he) hc hρ
  refine ⟨a, b, ha, hs, hb.trans ?_⟩
  exact (eval_norm _ _ ρ _).symm

/-! ### Reducibility and reduction -/

theorem wfD_sound (d : D y) : wfD d = true → d.Wf := by
  induction d using Dag.induct' with
  | var => intro; simp [Dag.Wf]
  | atom => intro; simp [Dag.Wf]
  | free f args ih =>
    intro h
    simp only [Dag.Wf]
    rw [wfD] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨h.1, fun d hd => ih d hd (h.2 ⟨d, hd⟩ (List.mem_attach _ _))⟩
  | comm f a b ia ib =>
    intro h
    simp only [Dag.Wf]
    rw [wfD] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨ia h.1, ib h.2⟩
  | ac f args ih =>
    intro h
    simp only [Dag.Wf]
    rw [wfD] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1, fun d hd => ih d hd (h.2 ⟨d, hd⟩ (List.mem_attach _ _))⟩

theorem not_normal_product {R : Root (Sig y)} (f : (Sig y).ACSym) {t : Term (Sig y)} (hn : ¬ Normal R t) :
    ∀ (ts : List (Term (Sig y))), t ∈ ts → ¬ Normal R (Dag.product f ts)
  | [], h => absurd h List.not_mem_nil
  | [u], h => by
    rw [List.mem_singleton.mp h] at hn
    exact hn
  | u :: v :: vs, h => by
    rw [Dag.product_cons_cons]
    intro normal
    rcases List.mem_cons.mp h with rfl | h
    · exact hn (normal_ac_children f normal).1
    · exact not_normal_product f hn (v :: vs) h (normal_ac_children f normal).2

theorem reducibleTop_sound [Interrupt] {th : Theory y} (g : th.Good) {vs : Nat → SortId} {t : D y}
    (h : reducibleTop th vs t = true) {ρ : Nat → Term (Sig y)} (hρ : ∀ j, HasSort (ρ j) (vs j)) :
    ¬ Normal (ruleRoot th.rules) (Dag.eval ρ t) := by
  unfold reducibleTop at h
  obtain ⟨e, he, hit⟩ := Array.any_eq_true'.mp h
  split at hit
  · next σ rest _ =>
    simp only [checkTop, g.checked, Bool.not_true, Bool.false_or] at hit
    exact fun normal => normal _ (top_step g (g.at_mem _ e he) hit hρ)
  · cases hit

theorem reducible_sound [Interrupt] {th : Theory y} (g : th.Good) {vs : Nat → SortId} {ρ : Nat → Term (Sig y)}
    (hρ : ∀ j, HasSort (ρ j) (vs j)) (t : D y) :
    reducible th vs t = true → t.Wf → ¬ Normal (ruleRoot th.rules) (Dag.eval ρ t) := by
  induction t using Dag.induct' with
  | var => intro h; simp [reducible] at h
  | atom => intro h; simp [reducible] at h
  | free f args ih =>
    intro h wf
    simp only [Dag.Wf] at wf
    rw [reducible] at h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨⟨d, hd⟩, _, hit⟩ | top
    · intro normal
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have arity : i < (Sig y).arity f := by
        show i < (y.free.getD f (#[], .msg)).1.size
        rw [← wf.1]; exact hi
      rw [Dag.eval_free] at normal
      have child := normal_free_child f _ normal ⟨i, arity⟩
      simp only [Dag.getD_map_eval ρ args i hi] at child
      exact ih _ hd hit (wf.2 _ hd) child
    · exact reducibleTop_sound g top hρ
  | comm f a b ia ib =>
    intro h wf
    simp only [Dag.Wf] at wf
    rw [reducible] at h
    simp only [Bool.or_eq_true] at h
    rw [Dag.eval_comm]
    rcases h with (ha | hb) | top
    · exact fun normal => ia ha wf.1 (normal_comm_children f normal).1
    · exact fun normal => ib hb wf.2 (normal_comm_children f normal).2
    · have := reducibleTop_sound g top hρ (t := .comm f a b)
      rwa [Dag.eval_comm] at this
  | ac f args ih =>
    intro h wf
    simp only [Dag.Wf] at wf
    rw [reducible] at h
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨⟨d, hd⟩, _, hit⟩ | top
    · rw [Dag.eval_ac]
      exact not_normal_product f (ih d hd hit (wf.2 d hd)) _ (List.mem_map_of_mem hd)
    · exact reducibleTop_sound g top hρ

theorem reducibleC_sound [Interrupt] {th : Theory y} (g : th.Good) {vs : Nat → SortId} {t : D y}
    (h : reducibleC th vs t = true) {ρ : Nat → Term (Sig y)} (hρ : ∀ j, HasSort (ρ j) (vs j)) :
    ¬ Normal (ruleRoot th.rules) (Dag.eval ρ t) := by
  unfold reducibleC at h
  simp only [g.checked, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact reducible_sound g hρ t h.1 (wfD_sound t h.2)

theorem mapM_both {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → Both (fun a b => g a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, rest, hr, rfl⟩ := h
    exact .cons hb (mapM_both hr)

theorem reduces_product {R : Root (Sig y)} (f : (Sig y).ACSym) {xs ys : List (Term (Sig y))}
    (h : Both (Reduces R) xs ys) : Reduces R (Dag.product f xs) (Dag.product f ys) := by
  induction h with
  | nil => exact .basis (.refl _)
  | @cons a b as bs hab rest ih =>
    cases rest with
    | nil => exact hab
    | cons hcd rest' =>
      rw [Dag.product_cons _ (List.cons_ne_nil _ _), Dag.product_cons _ (List.cons_ne_nil _ _)]
      exact .ac f hab ih

theorem reduces_free {R : Root (Sig y)} {f : (Sig y).FreeSym} {xs ys : List (Term (Sig y))}
    (h : Both (Reduces R) xs ys) :
    Reduces R (.free f fun i => xs.getD i.val Dag.dflt) (.free f fun i => ys.getD i.val Dag.dflt) := by
  apply Reduces.free
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i.val < xs.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.length ▸ hi)]
    exact h.get _ hi (h.length ▸ hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.getElem?_eq_none (h.length ▸ Nat.le_of_not_lt hi)]
    exact .basis (.refl _)

/-- The reductions of the generator follow rewrite steps of its theory. -/
theorem nf_sound [Interrupt] {th : Theory y} (g : th.Good) {vs : Nat → SortId} {ρ : Nat → Term (Sig y)}
    (hρ : ∀ j, HasSort (ρ j) (vs j)) :
    ∀ n t u, nf th vs n t = some u → Reduces (ruleRoot th.rules) (Dag.eval ρ t) (Dag.eval ρ u) := by
  intro n
  induction n with
  | zero => intro t u h; simp [nf] at h
  | succ n ih =>
    intro t u h
    rw [nf.eq_def] at h
    simp only [Interrupt.guard] at h
    obtain ⟨t', hin, hrest⟩ := Option.bind_eq_some_iff.mp h
    have inner : Reduces (ruleRoot th.rules) (Dag.eval ρ t) (Dag.eval ρ t') := by
      cases t with
      | free f args =>
        obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp hin
        rw [Dag.eval_free, Dag.eval_free]
        exact reduces_free ((mapM_both has).map (f := Dag.eval ρ) (g := Dag.eval ρ) fun a b e => ih a b e)
      | comm f a b =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hin
        obtain ⟨a', ha, b', hb, rfl⟩ := hin
        refine .trans ?_ (.basis (Dag.eval_mkComm _ _ ρ f a' b').symm)
        rw [Dag.eval_comm, Dag.eval_comm]
        exact .comm f (ih a a' ha) (ih b b' hb)
      | ac f args =>
        obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp hin
        refine .trans ?_ (.basis (Dag.eval_normAC _ _ ρ f as).symm)
        rw [Dag.eval_ac, Dag.eval_ac]
        exact reduces_product f ((mapM_both has).map (f := Dag.eval ρ) (g := Dag.eval ρ) fun a b e => ih a b e)
      | var i => cases hin; exact .basis (.refl _)
      | atom a => cases hin; exact .basis (.refl _)
    split at hrest
    · next u' hu =>
      have step : Reduces (ruleRoot th.rules) (Dag.eval ρ t') (Dag.eval ρ u') :=
        .step (rewriteTop_sound g hu hρ)
      have later : Reduces (ruleRoot th.rules) (Dag.eval ρ u') (Dag.eval ρ u) := ih u' u hrest
      exact Reduces.trans inner (Reduces.trans step later)
    · cases hrest
      exact inner

end TamarinAlgebra.MaudeVariants
