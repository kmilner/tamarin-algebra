import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariants
import TamarinAlgebra.Maude.Variants.MaudeVariantsReach
import TamarinAlgebra.Maude.Variants.MaudeVariantsDescent

/-!
# The listed variants of the contract export reach and descend

In the signature of the generator, the variants that `answer` lists, once its
checks passed and one narrowing step does what `NarrowSpec` says, are a family
closed by descent without the normality of its images (`Reach`) for the
arguments of the query: each variant is the point whose images are its
bindings (as any substitution that agrees with them on the query variables)
and whose values are the arguments of its term, over the variables `base + k`
of its slots.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting MaudeVariantsReach ReferenceVariantFrontier

variable {y : Syms}

/-- The variable of slot `k` of a variant in a reply: `base + k`. -/
def slotTerm (v : Variant y) (k : Nat) : Term (Sig y) := .var ⟨base + k, v.sortFn k⟩

/-- The variable of the slot `8 * id + c` of a decoded row: `x<id>` of sort code `c`. -/
def rawTerm (s : Nat) : Term (Sig y) := .var ⟨s / 8, (sortOfCode (s % 8)).getD .msg⟩

/-- The query variable of binding `j`. -/
def qvar (qsorts : Array SortId) (qnames : Array Nat) (order : Array Nat) (j : Nat) : Variable :=
  ⟨qnames.getD (order.getD j 0) 0, qsorts.getD (order.getD j 0) .msg⟩

/-- The values of a listed variant: the arguments of its term. -/
def valuesOf (wrap n : Nat) (v : Variant y) (i : Fin n) : Term (Sig y) :=
  Dag.eval (slotTerm v) (((components wrap n v.term).getD []).getD i.val (.var 0))

/-! ### The fact wrapper as a term -/

section Spine
variable (w : Nat)

/-- The list `cons(x₁, cons(x₂, … nil))` of the wrapper at `w`, as a term. -/
def spineT : List (Term (Sig y)) → Term (Sig y)
  | [] => .free (w + 2) fun i => ([] : List (Term (Sig y))).getD i.val Dag.dflt
  | x :: xs => .free (w + 1) fun i => [x, spineT xs].getD i.val Dag.dflt

/-- The fact wrapper at `w` of the terms `xs`. -/
def wrapT (xs : List (Term (Sig y))) : Term (Sig y) :=
  .free w fun i => [spineT w xs].getD i.val Dag.dflt

/-- The list of the wrapper at `w`, as a dag. -/
def spineD (cs : List (D y)) : D y := cs.foldr (fun a rest => .free (w + 1) [a, rest]) (.free (w + 2) [])

/-- The fact wrapper at `w`, as a dag (`wrapArgs`). -/
def wrapD (cs : List (D y)) : D y := .free w [spineD w cs]

theorem eval_spineD (ρ : Nat → Term (Sig y)) : ∀ cs : List (D y),
    Dag.eval ρ (spineD w cs) = spineT w (cs.map (Dag.eval ρ))
  | [] => by simp [spineD, spineT, Dag.eval_free]
  | c :: cs => by
    show Dag.eval ρ (.free (w + 1) [c, spineD w cs]) = _
    rw [Dag.eval_free]
    simp only [List.map_cons, List.map_nil, eval_spineD ρ cs, spineT]

theorem eval_wrapD (ρ : Nat → Term (Sig y)) (cs : List (D y)) :
    Dag.eval ρ (wrapD w cs) = wrapT w (cs.map (Dag.eval ρ)) := by
  simp only [wrapD, Dag.eval_free, List.map_cons, List.map_nil, eval_spineD, wrapT]

end Spine

/-! ### Lists related entry by entry -/

theorem Both.comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hRS : ∀ a b c, R a b → S b c → T a c) : ∀ {xs ys zs}, Both R xs ys → Both S ys zs → Both T xs zs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons r h, .cons s k => .cons (hRS _ _ _ r s) (Both.comp hRS h k)

theorem Both.imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {xs ys}, Both R xs ys → Both S xs ys
  | _, _, .nil => .nil
  | _, _, .cons r h => .cons (hRS _ _ r) (Both.imp hRS h)

theorem Both.refl' {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) : ∀ xs : List α, Both R xs xs
  | [] => .nil
  | _ :: xs => .cons (hR _) (Both.refl' hR xs)

theorem Both.set {α β : Type} {R : α → β → Prop} {a : α} {b : β} (r : R a b) :
    ∀ {xs ys} (j : Nat), Both R xs ys → Both R (xs.set j a) (ys.set j b)
  | _, _, _, .nil => .nil
  | _, _, 0, .cons _ h => .cons r h
  | _, _, j + 1, .cons r' h => .cons r' (Both.set r j h)

theorem Both.getD {R : Term (Sig y) → Term (Sig y) → Prop} (hR : R Dag.dflt Dag.dflt) :
    ∀ {xs ys}, Both R xs ys → ∀ i, R (xs.getD i Dag.dflt) (ys.getD i Dag.dflt)
  | _, _, .nil, _ => by simpa using hR
  | _, _, .cons r _, 0 => by simpa using r
  | _, _, .cons _ h, i + 1 => by simpa using Both.getD hR h i

/-! ### Inversions at a free symbol -/

theorem equivB_free_inv {s : Signature} {a b : Term s} (h : EquivB a b) :
    (∀ f x, a = .free f x → ∃ x', b = .free f x' ∧ ∀ i, EquivB (x i) (x' i)) ∧
    (∀ f x, b = .free f x → ∃ x', a = .free f x' ∧ ∀ i, EquivB (x' i) (x i)) := by
  induction h with
  | refl t => exact ⟨fun f x e => ⟨x, e, fun i => .refl _⟩, fun f x e => ⟨x, e, fun i => .refl _⟩⟩
  | symm _ ih =>
    exact ⟨fun f x e => let ⟨x', e', h⟩ := ih.2 f x e; ⟨x', e', fun i => (h i).symm⟩,
      fun f x e => let ⟨x', e', h⟩ := ih.1 f x e; ⟨x', e', fun i => (h i).symm⟩⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun f x e => let ⟨x1, e1, h1⟩ := ih1.1 f x e; let ⟨x2, e2, h2⟩ := ih2.1 f x1 e1
        ⟨x2, e2, fun i => (h1 i).trans (h2 i)⟩,
      fun f x e => let ⟨x1, e1, h1⟩ := ih2.2 f x e; let ⟨x2, e2, h2⟩ := ih1.2 f x1 e1
        ⟨x2, e2, fun i => (h2 i).trans (h1 i)⟩⟩
  | free f a b h _ =>
    exact ⟨fun f' x e => (by cases e; exact ⟨b, rfl, h⟩), fun f' x e => (by cases e; exact ⟨a, rfl, h⟩)⟩
  | comm_congr | ac_congr | comm_swap | ac_swap | ac_assoc =>
    exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩

theorem step_free_inv {s : Signature} {R : Root s} {f : s.FreeSym} {x : Fin (s.arity f) → Term s} {b : Term s}
    (nr : ∀ b, ¬ R (.free f x) b) (h : Step R (.free f x) b) :
    ∃ i u, Step R (x i) u ∧ b = .free f (fun j => if j = i then u else x j) := by
  cases h with
  | root r => exact absurd r (nr _)
  | free _ _ i st => exact ⟨i, _, st, rfl⟩

theorem fun_eq_getD {s : Signature} {n : Nat} (g : Fin n → Term s) (l : List (Term s)) (hl : l.length = n)
    (h : ∀ i (hi : i < n), g ⟨i, hi⟩ = l[i]'(hl ▸ hi)) : g = fun i => l.getD i.val Dag.dflt := by
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ i.isLt), Option.getD_some]
  exact h i.val i.isLt

section Inv
variable {w : Nat} {R : Root (Sig y)}

theorem equiv_spine_congr : ∀ {xs ys : List (Term (Sig y))}, Both EquivB xs ys →
    EquivB (spineT w xs) (spineT w ys)
  | _, _, .nil => .refl _
  | _, _, .cons r h => by
    rw [spineT, spineT]
    exact .free _ _ _ fun i => Both.getD (.refl _) (.cons r (.cons (equiv_spine_congr h) .nil)) i.val

theorem equiv_wrap_congr {xs ys : List (Term (Sig y))} (h : Both EquivB xs ys) :
    EquivB (wrapT w xs) (wrapT w ys) := by
  rw [wrapT, wrapT]
  exact .free _ _ _ fun i => Both.getD (.refl _) (.cons (equiv_spine_congr h) .nil) i.val

theorem equiv_spine (h0 : (Sig y).arity (w + 2) = 0) : ∀ (xs : List (Term (Sig y))),
    (0 < xs.length → (Sig y).arity (w + 1) = 2) → ∀ {b}, EquivB (spineT w xs) b →
    ∃ ys, b = spineT w ys ∧ Both EquivB xs ys
  | [], _, b, h => by
    simp only [spineT] at h
    obtain ⟨x', rfl, _⟩ := (equivB_free_inv h).1 _ _ rfl
    refine ⟨[], ?_, .nil⟩
    rw [spineT]; congr 1
    exact fun_eq_getD _ _ h0.symm (fun i hi => absurd hi (by omega))
  | x :: xs, h2, b, h => by
    have a2 := h2 (by simp)
    simp only [spineT] at h
    obtain ⟨x', rfl, hx⟩ := (equivB_free_inv h).1 _ _ rfl
    have e0 := hx ⟨0, by omega⟩
    have e1 := hx ⟨1, by omega⟩
    simp only [List.getD_eq_getElem?_getD] at e0 e1
    simp at e0 e1
    obtain ⟨ys, hys, hb⟩ := equiv_spine h0 xs (fun _ => a2) e1
    refine ⟨x' ⟨0, by omega⟩ :: ys, ?_, .cons e0 hb⟩
    rw [spineT]; congr 1
    refine fun_eq_getD _ _ a2.symm fun i hi => ?_
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rfl
    · simpa using hys

theorem equiv_wrap (h1 : (Sig y).arity w = 1) (h0 : (Sig y).arity (w + 2) = 0) (xs : List (Term (Sig y)))
    (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) {b} (h : EquivB (wrapT w xs) b) :
    ∃ ys, b = wrapT w ys ∧ Both EquivB xs ys := by
  simp only [wrapT] at h
  obtain ⟨x', rfl, hx⟩ := (equivB_free_inv h).1 _ _ rfl
  have e0 := hx ⟨0, by omega⟩
  simp only [List.getD_eq_getElem?_getD] at e0
  simp at e0
  obtain ⟨ys, hys, hb⟩ := equiv_spine h0 xs h2 e0
  refine ⟨ys, ?_, hb⟩
  rw [wrapT]; congr 1
  refine fun_eq_getD _ _ h1.symm fun k hk => ?_
  have : k = 0 := by omega
  subst this; simpa using hys

theorem step_spine (nr : ∀ f x b, R (.free f x) b → f < w) (h0 : (Sig y).arity (w + 2) = 0) :
    ∀ (xs : List (Term (Sig y))), (0 < xs.length → (Sig y).arity (w + 1) = 2) → ∀ {b}, Step R (spineT w xs) b →
    ∃ j, ∃ hj : j < xs.length, ∃ u, Step R xs[j] u ∧ b = spineT w (xs.set j u)
  | [], _, b, h => by
    simp only [spineT] at h
    obtain ⟨i, _, _, _⟩ := step_free_inv (fun b r => Nat.not_lt.mpr (Nat.le_add_right w 2) (nr _ _ _ r)) h
    exact absurd i.isLt (by omega)
  | x :: xs, h2, b, h => by
    have a2 := h2 (by simp)
    simp only [spineT] at h
    obtain ⟨i, u, st, rfl⟩ := step_free_inv (fun b r => Nat.not_lt.mpr (Nat.le_add_right w 1) (nr _ _ _ r)) h
    have hi := i.isLt
    have : i.val = 0 ∨ i.val = 1 := by omega
    rcases this with e | e
    · refine ⟨0, by simp, u, by simpa [e] using st, ?_⟩
      rw [List.set_cons_zero, spineT]; congr 1
      refine fun_eq_getD _ _ a2.symm fun k hk => ?_
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · simp [Fin.ext_iff, e]
      · simp [Fin.ext_iff, e]
    · have st' : Step R (spineT w xs) u := by simpa [e] using st
      obtain ⟨j, hj, u', st'', rfl⟩ := step_spine nr h0 xs (fun _ => a2) st'
      refine ⟨j + 1, by simp; omega, u', by simpa using st'', ?_⟩
      rw [List.set_cons_succ, spineT]; congr 1
      refine fun_eq_getD _ _ a2.symm fun k hk => ?_
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · simp [Fin.ext_iff, e]
      · simp [Fin.ext_iff, e]

theorem step_wrap (nr : ∀ f x b, R (.free f x) b → f < w) (h1 : (Sig y).arity w = 1)
    (h0 : (Sig y).arity (w + 2) = 0) (xs : List (Term (Sig y)))
    (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) {b} (h : Step R (wrapT w xs) b) :
    ∃ j, ∃ hj : j < xs.length, ∃ u, Step R xs[j] u ∧ b = wrapT w (xs.set j u) := by
  simp only [wrapT] at h
  obtain ⟨i, u, st, rfl⟩ := step_free_inv (fun b r => Nat.lt_irrefl w (nr _ _ _ r)) h
  have hi := i.isLt
  have e : i.val = 0 := by omega
  have st' : Step R (spineT w xs) u := by simpa [e] using st
  obtain ⟨j, hj, u', st'', rfl⟩ := step_spine nr h0 xs h2 st'
  refine ⟨j, hj, u', st'', ?_⟩
  rw [wrapT]; congr 1
  refine fun_eq_getD _ _ h1.symm fun k hk => ?_
  have : k = 0 := by omega
  subst this; simp [Fin.ext_iff, e]

theorem stepModulo_wrap (nr : ∀ f x b, R (.free f x) b → f < w) (h1 : (Sig y).arity w = 1)
    (h0 : (Sig y).arity (w + 2) = 0) (xs : List (Term (Sig y)))
    (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) {b} (h : StepModulo R (wrapT w xs) b) :
    ∃ j, ∃ hj : j < xs.length, ∃ u, StepModulo R xs[j] u ∧
      ∃ ys, b = wrapT w ys ∧ Both EquivB (xs.set j u) ys := by
  obtain ⟨a', b', ea, st, eb⟩ := h
  obtain ⟨xs', rfl, hx⟩ := equiv_wrap h1 h0 xs h2 ea
  have hl := hx.length
  obtain ⟨j, hj, u, st', rfl⟩ := step_wrap nr h1 h0 xs' (by rw [← hl]; exact h2) st
  obtain ⟨ys, rfl, hy⟩ := equiv_wrap h1 h0 _ (by rw [List.length_set, ← hl]; exact h2) eb
  refine ⟨j, hl ▸ hj, u, ⟨xs'[j], u, hx.get j _ hj, st', .refl _⟩, ys, rfl, ?_⟩
  exact Both.comp (R := EquivB) (S := EquivB) (T := EquivB) (fun _ _ _ a b => EquivB.trans a b)
    (Both.set (R := EquivB) (.refl u) j hx) hy

theorem stepModulo_spine (nr : ∀ f x b, R (.free f x) b → f < w) (h0 : (Sig y).arity (w + 2) = 0)
    (xs : List (Term (Sig y))) (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) {b}
    (h : StepModulo R (spineT w xs) b) :
    ∃ j, ∃ hj : j < xs.length, ∃ u, StepModulo R xs[j] u ∧
      ∃ ys, b = spineT w ys ∧ Both EquivB (xs.set j u) ys := by
  obtain ⟨a', b', ea, st, eb⟩ := h
  obtain ⟨xs', rfl, hx⟩ := equiv_spine h0 xs h2 ea
  have hl := hx.length
  obtain ⟨j, hj, u, st', rfl⟩ := step_spine nr h0 xs' (by rw [← hl]; exact h2) st
  obtain ⟨ys, rfl, hy⟩ := equiv_spine h0 _ (by rw [List.length_set, ← hl]; exact h2) eb
  refine ⟨j, hl ▸ hj, u, ⟨xs'[j], u, hx.get j _ hj, st', .refl _⟩, ys, rfl, ?_⟩
  exact Both.comp (R := EquivB) (S := EquivB) (T := EquivB) (fun _ _ _ a b => EquivB.trans a b)
    (Both.set (R := EquivB) (.refl u) j hx) hy

private theorem both_step {xs ys : List (Term (Sig y))} {j : Nat} (hj : j < xs.length) {u : Term (Sig y)}
    (st : StepModulo R xs[j] u) (h : Both EquivB (xs.set j u) ys) : Both (Reduces R) xs ys := by
  have hs : Both (Reduces R) xs (xs.set j u) := by
    have := Both.set (R := Reduces R) (.step st) j (Both.refl' (fun _ => .basis (.refl _)) xs)
    rwa [List.set_getElem_self] at this
  exact Both.comp (R := Reduces R) (S := EquivB) (T := Reduces R) (fun _ _ _ a b => Reduces.trans a (.basis b)) hs h

/-- Reductions from the wrapper of `xs` reduce each of `xs`. -/
theorem reduces_wrap_inv (nr : ∀ f x b, R (.free f x) b → f < w) (h1 : (Sig y).arity w = 1)
    (h0 : (Sig y).arity (w + 2) = 0) {a b : Term (Sig y)} (h : Reduces R a b) :
    (∀ xs, (0 < xs.length → (Sig y).arity (w + 1) = 2) → a = spineT w xs →
      ∃ ys, b = spineT w ys ∧ Both (Reduces R) xs ys) ∧
    (∀ xs, (0 < xs.length → (Sig y).arity (w + 1) = 2) → a = wrapT w xs →
      ∃ ys, b = wrapT w ys ∧ Both (Reduces R) xs ys) := by
  induction h with
  | basis e =>
    refine ⟨fun xs h2 ha => ?_, fun xs h2 ha => ?_⟩
    · subst ha
      obtain ⟨ys, rfl, hb⟩ := equiv_spine h0 xs h2 e
      exact ⟨ys, rfl, Both.imp (fun _ _ => .basis) hb⟩
    · subst ha
      obtain ⟨ys, rfl, hb⟩ := equiv_wrap h1 h0 xs h2 e
      exact ⟨ys, rfl, Both.imp (fun _ _ => .basis) hb⟩
  | step st =>
    refine ⟨fun xs h2 ha => ?_, fun xs h2 ha => ?_⟩
    · subst ha
      obtain ⟨j, hj, u, st', ys, rfl, hy⟩ := stepModulo_spine nr h0 xs h2 st
      exact ⟨ys, rfl, both_step hj st' hy⟩
    · subst ha
      obtain ⟨j, hj, u, st', ys, rfl, hy⟩ := stepModulo_wrap nr h1 h0 xs h2 st
      exact ⟨ys, rfl, both_step hj st' hy⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun xs h2 ha => ?_, fun xs h2 ha => ?_⟩
    · obtain ⟨ys, hb, hy⟩ := ih1.1 xs h2 ha
      obtain ⟨zs, hc, hz⟩ := ih2.1 ys (by rw [← hy.length]; exact h2) hb
      exact ⟨zs, hc, Both.comp (R := Reduces R) (S := Reduces R) (T := Reduces R) (fun _ _ _ a b => Reduces.trans a b) hy hz⟩
    · obtain ⟨ys, hb, hy⟩ := ih1.2 xs h2 ha
      obtain ⟨zs, hc, hz⟩ := ih2.2 ys (by rw [← hy.length]; exact h2) hb
      exact ⟨zs, hc, Both.comp (R := Reduces R) (S := Reduces R) (T := Reduces R) (fun _ _ _ a b => Reduces.trans a b) hy hz⟩
  | free f a b h ih =>
    refine ⟨fun xs h2 ha => ?_, fun xs h2 ha => ?_⟩
    · cases xs with
      | nil =>
        rw [spineT] at ha
        cases ha
        refine ⟨[], ?_, .nil⟩
        rw [spineT]; congr 1
        exact fun_eq_getD _ _ h0.symm (fun i hi => absurd hi (by omega))
      | cons x xs =>
        have a2 := h2 (by simp)
        rw [spineT] at ha
        cases ha
        have r0 := h ⟨0, by omega⟩
        simp at r0
        obtain ⟨ys, hys, hy⟩ := (ih ⟨1, by omega⟩).1 xs (fun _ => a2) (by simp)
        refine ⟨b ⟨0, by omega⟩ :: ys, ?_, .cons r0 hy⟩
        rw [spineT]; congr 1
        refine fun_eq_getD _ _ a2.symm fun i hi => ?_
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rfl
        · simpa using hys
    · rw [wrapT] at ha
      cases ha
      obtain ⟨ys, hys, hy⟩ := (ih ⟨0, by omega⟩).1 xs h2 (by simp)
      refine ⟨ys, ?_, hy⟩
      rw [wrapT]; congr 1
      refine fun_eq_getD _ _ h1.symm fun k hk => ?_
      have : k = 0 := by omega
      subst this; simpa using hys
  | comm | ac =>
    refine ⟨fun xs _ ha => ?_, fun xs _ ha => ?_⟩
    · cases xs <;> simp [spineT] at ha
    · simp [wrapT] at ha

theorem spineT_inj : ∀ {xs ys : List (Term (Sig y))}, (0 < xs.length → (Sig y).arity (w + 1) = 2) →
    spineT w xs = spineT w ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, e => by simp [spineT] at e
  | _ :: _, [], _, e => by simp [spineT] at e
  | x :: xs, z :: zs, h2, e => by
    have a2 := h2 (by simp)
    have a2' : (y.free.getD (w + 1) (#[], MS.msg)).1.size = 2 := a2
    simp only [spineT, Term.free.injEq, heq_eq_eq, true_and] at e
    have e0 := congrFun e ⟨0, by omega⟩
    have e1 := congrFun e ⟨1, by omega⟩
    simp at e0 e1
    rw [e0, spineT_inj (fun _ => a2) e1]

theorem wrapT_inj {xs ys : List (Term (Sig y))} (h1 : (Sig y).arity w = 1)
    (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) (e : wrapT w xs = wrapT w ys) : xs = ys := by
  have h1' : (y.free.getD w (#[], MS.msg)).1.size = 1 := h1
  simp only [wrapT, Term.free.injEq, heq_eq_eq, true_and] at e
  have e0 := congrFun e ⟨0, by omega⟩
  simp at e0
  exact spineT_inj h2 e0

/-- A step in one entry is a step of the wrapper. -/
theorem step_spine_lift (h0 : (Sig y).arity (w + 2) = 0) : ∀ (xs : List (Term (Sig y))),
    (0 < xs.length → (Sig y).arity (w + 1) = 2) → ∀ j (hj : j < xs.length) {u}, Step R xs[j] u →
    Step R (spineT w xs) (spineT w (xs.set j u))
  | [], _, j, hj, _, _ => absurd hj (by simp)
  | x :: xs, h2, 0, _, u, st => by
    have a2 := h2 (by simp)
    rw [List.set_cons_zero, spineT, spineT]
    have p0 : 0 < (Sig y).arity (w + 1) := by omega
    have := Step.free (root := R) (w + 1) (fun i => [x, spineT w xs].getD i.val Dag.dflt) ⟨0, p0⟩
      (u := u) (by simpa using st)
    rw [fun_eq_getD (fun j : Fin ((Sig y).arity (w + 1)) =>
      if j = ⟨0, p0⟩ then u else [x, spineT w xs].getD j.val Dag.dflt) [u, spineT w xs] a2.symm
      fun k hk => ?_] at this
    · exact this
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp [Fin.ext_iff]
  | x :: xs, h2, j + 1, hj, u, st => by
    have a2 := h2 (by simp)
    rw [List.set_cons_succ, spineT, spineT]
    have p1 : 1 < (Sig y).arity (w + 1) := by omega
    have := Step.free (root := R) (w + 1) (fun i => [x, spineT w xs].getD i.val Dag.dflt) ⟨1, p1⟩
      (u := spineT w (xs.set j u))
      (by simpa using step_spine_lift h0 xs (fun _ => a2) j (by simpa using hj) (by simpa using st))
    rw [fun_eq_getD (fun k : Fin ((Sig y).arity (w + 1)) =>
      if k = ⟨1, p1⟩ then spineT w (xs.set j u) else [x, spineT w xs].getD k.val Dag.dflt)
      [x, spineT w (xs.set j u)] a2.symm fun k hk => ?_] at this
    · exact this
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [Fin.ext_iff]
    · simp

theorem stepModulo_wrap_lift (h1 : (Sig y).arity w = 1) (h0 : (Sig y).arity (w + 2) = 0)
    (xs : List (Term (Sig y))) (h2 : 0 < xs.length → (Sig y).arity (w + 1) = 2) (j : Nat)
    (hj : j < xs.length) {u} (st : StepModulo R xs[j] u) :
    StepModulo R (wrapT w xs) (wrapT w (xs.set j u)) := by
  obtain ⟨a', b', ea, st', eb⟩ := st
  have hl : j < (xs.set j a').length := by simpa using hj
  have inner := step_spine_lift (R := R) h0 (xs.set j a') (by simpa using h2) j hl
    (u := b') (by simpa using st')
  rw [List.set_set] at inner
  refine ⟨wrapT w (xs.set j a'), wrapT w (xs.set j b'), ?_, ?_, ?_⟩
  · apply equiv_wrap_congr
    have := Both.set (R := EquivB) ea j (Both.refl' (fun _ => .refl _) xs)
    rwa [List.set_getElem_self] at this
  · rw [wrapT, wrapT]
    have p0 : 0 < (Sig y).arity w := by omega
    have := Step.free (root := R) w (fun i => [spineT w (xs.set j a')].getD i.val Dag.dflt) ⟨0, p0⟩
      (u := spineT w (xs.set j b')) (by simpa using inner)
    rw [fun_eq_getD (fun k : Fin ((Sig y).arity w) =>
      if k = ⟨0, p0⟩ then spineT w (xs.set j b') else [spineT w (xs.set j a')].getD k.val Dag.dflt)
      [spineT w (xs.set j b')] h1.symm fun k hk => ?_] at this
    · exact this
    have : k = 0 := by omega
    subst this; simp
  · apply equiv_wrap_congr
    exact Both.set eb j (Both.refl' (fun _ => .refl _) xs)

end Inv

/-! ### The slots of the query -/

private theorem mem_foldl_dfsVars (args : List (D y))
    (ih : ∀ d ∈ args, ∀ acc x, x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars) :
    ∀ acc x, x ∈ args.foldl dfsVars acc ↔ x ∈ acc ∨ x ∈ args.flatMap Dag.vars := by
  induction args with
  | nil => simp
  | cons d ds ihs =>
    intro acc x
    rw [List.foldl_cons, ihs (fun d' hd' => ih d' (List.mem_cons_of_mem _ hd')), ih d List.mem_cons_self]
    simp [or_assoc]

theorem mem_dfsVars (d : D y) : ∀ (acc : Array Nat) (x : Nat), x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars := by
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

theorem mem_normShallow (r : Ranks (Sig y)) (so : Nat → Option SortId) (d : D y) :
    ∀ x, x ∈ (normShallow r so d).vars ↔ x ∈ d.vars := by
  induction d using Dag.induct' with
  | var i => simp [normShallow]
  | atom a => simp [normShallow]
  | free f args ih =>
    intro x
    simp only [normShallow, Dag.vars_free, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d, hd, (ih d hd x).mp hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, (ih d hd x).mpr hx⟩
  | comm f a b ia ib =>
    intro x
    simp only [normShallow, Dag.mkComm]
    split
    · simp only [Dag.vars, List.mem_append, ia, ib]; exact or_comm
    · simp only [Dag.vars, List.mem_append, ia, ib]
  | ac f args ih =>
    intro x
    simp only [normShallow, Dag.vars_ac, List.mem_flatMap, List.attach_map_val]
    constructor
    · rintro ⟨d', hd', hx⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hd')
      exact ⟨d, hd, (ih d hd x).mp hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨_, (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem hd), (ih d hd x).mpr hx⟩

private theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr' fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem vars_rename (θ : Nat → Nat) (d : D y) : (rename θ d).vars = d.vars.map θ := by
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

private theorem hashFold_keep (k : Nat) : ∀ (L : List (Nat × Nat)) (m : Std.HashMap Nat Nat),
    k ∉ L.map Prod.fst → (L.foldl (fun m (x : Nat × Nat) => m.insert x.1 x.2) m).getD k 0 = m.getD k 0
  | [], _, _ => rfl
  | (v, j) :: L, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, hashFold_keep k L _ h.2, Std.HashMap.getD_insert]
    have : (v == k) = false := by simpa using Ne.symm h.1
    simp [this]

private theorem hashFold_mem : ∀ (L : List (Nat × Nat)) (m : Std.HashMap Nat Nat) (k : Nat),
    k ∈ L.map Prod.fst → (k, (L.foldl (fun m (x : Nat × Nat) => m.insert x.1 x.2) m).getD k 0) ∈ L
  | [], _, _, h => by simp at h
  | (v, j) :: L, m, k, h => by
    rw [List.foldl_cons]
    by_cases hk : k ∈ L.map Prod.fst
    · exact List.mem_cons_of_mem _ (hashFold_mem L _ k hk)
    · have hv : k = v ∨ k ∈ L.map Prod.fst := by simpa using h
      have hv : k = v := hv.resolve_right hk
      subst hv
      rw [hashFold_keep k L _ hk]
      simp

/-- The slots of the numbered query: slot `sl s` for the raw slot `s`. -/
theorem numbered_spec {lay : Layout} {d qn : D lay.syms} {qsorts : Array SortId} {qnames : Array Nat}
    (h : numbered lay [d] = ([qn], qsorts, qnames)) :
    ∃ sl : Nat → Nat, qn = rename sl d ∧ ∀ s ∈ d.vars, sl s < qsorts.size ∧ qnames.getD (sl s) 0 = s / 8 ∧
      qsorts.getD (sl s) .msg = (sortOfCode (s % 8)).getD .msg := by
  simp only [numbered, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, Prod.mk.injEq,
    List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨_, rfl, fun s hs => ?_⟩
  have hv : s ∈ dfsVars #[] d := (mem_dfsVars d #[] s).mpr (.inr hs)
  obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.mp hv
  have hin : (dfsVars #[] d)[p] ∈ (dfsVars #[] d).zipIdx.toList.map Prod.fst :=
    List.mem_map.mpr ⟨((dfsVars #[] d)[p], p), by
      rw [Array.toList_zipIdx]; exact List.mem_zipIdx_iff_getElem?.mpr (by simp), rfl⟩
  have mem := hashFold_mem (dfsVars #[] d).zipIdx.toList {} _ hin
  rw [Array.foldl_toList] at mem
  obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (Array.mem_def.mpr mem)
  refine ⟨by rw [Array.size_map]; exact lt, ?_, ?_⟩ <;>
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem lt, Option.map_some,
      Option.getD_some, ← eq]

private theorem setFold_keep (k : Nat) : ∀ (L : List (Nat × Nat)) (a : Array Nat),
    k ∉ L.map Prod.fst → (L.foldl (fun a (x : Nat × Nat) => a.setIfInBounds x.1 x.2) a).getD k 0 = a.getD k 0
  | [], _, _ => rfl
  | (v, j) :: L, a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, setFold_keep k L _ h.2]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Ne.symm h.1, ite_false]

private theorem setFold_mem (n : Nat) : ∀ (L : List (Nat × Nat)) (a : Array Nat) (k : Nat), a.size = n →
    (∀ x ∈ L, x.1 < n) → k ∈ L.map Prod.fst →
    (k, (L.foldl (fun a (x : Nat × Nat) => a.setIfInBounds x.1 x.2) a).getD k 0) ∈ L
  | [], _, _, _, _, h => by simp at h
  | (v, j) :: L, a, k, ha, hL, h => by
    rw [List.foldl_cons]
    by_cases hk : k ∈ L.map Prod.fst
    · exact List.mem_cons_of_mem _ (setFold_mem n L _ k (by simp [ha]) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hk)
    · have hv : k = v ∨ k ∈ L.map Prod.fst := by simpa using h
      have hv : k = v := hv.resolve_right hk
      subst hv
      rw [setFold_keep k L _ hk]
      have : k < a.size := ha ▸ hL _ List.mem_cons_self
      simp [Array.getD_eq_getD_getElem?, this]

/-- The variable of the raw slot `s` of a decoded row (`rawTerm`). -/
def rawVar (s : Nat) : Variable := ⟨s / 8, (sortOfCode (s % 8)).getD .msg⟩

/-- What the numbering of the query and the root of the search tell about the
query `d`: the input of the root's normal form is `d` over the bindings, and
the query variables of the bindings are the variables of `d`. -/
theorem query_spec [Interrupt] {lay : Layout} {th : Theory lay.syms} {d qn : D lay.syms} {qsorts : Array SortId}
    {qnames : Array Nat} {order : Array Nat} (hnum : numbered lay [d] = ([qn], qsorts, qnames))
    (horder : order = dfsVars #[] (normShallow (th.rt.ranks (qnames.getD · 0)) (fun i => qsorts[i]?) qn)) :
    ∃ jOf : Nat → Nat,
      (∀ μ, EquivB (Dag.eval μ (rootInput th qsorts qnames qn order)) (Dag.eval (fun s => μ (jOf s)) d)) ∧
      (∀ s ∈ d.vars, jOf s < order.size ∧ qvar qsorts qnames order (jOf s) = rawVar s) ∧
      (∀ j < order.size, ∃ s ∈ d.vars, qvar qsorts qnames order j = rawVar s) := by
  obtain ⟨sl, rfl, hsl⟩ := numbered_spec hnum
  have inOrder : ∀ p, p ∈ order ↔ ∃ s ∈ d.vars, sl s = p := by
    intro p
    rw [horder, mem_dfsVars, mem_normShallow, vars_rename]
    simp
  have small : ∀ x ∈ order.zipIdx.toList, x.1 < qsorts.size := by
    intro x hx
    obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (x := x.1) (i := x.2) (Array.mem_def.mpr hx)
    obtain ⟨s, hs, e⟩ := (inOrder x.1).mp (eq ▸ Array.getElem_mem lt)
    exact e ▸ (hsl s hs).1
  have qv : ∀ s ∈ d.vars, ∀ j (hj : j < order.size), order[j] = sl s → qvar qsorts qnames order j = rawVar s := by
    intro s hs j hj e
    simp only [qvar, rawVar, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, e]
    obtain ⟨_, h1, h2⟩ := hsl s hs
    simp only [Array.getD_eq_getD_getElem?] at h1 h2
    rw [h1, h2]
  refine ⟨fun s => (order.zipIdx.toList.foldl (fun a (x : Nat × Nat) => a.setIfInBounds x.1 x.2)
    (Array.replicate qsorts.size 0)).getD (sl s) 0, fun μ => ?_, fun s hs => ?_, fun j hj => ?_⟩
  · simp only [rootInput]
    refine (eval_norm _ _ _ _).trans ?_
    rw [eval_rename]
    refine (eval_norm _ _ _ _).trans ?_
    rw [eval_rename, ← Array.foldl_toList]
    exact .refl _
  · have hin : sl s ∈ order.zipIdx.toList.map Prod.fst := by
      obtain ⟨p, hp, e⟩ := Array.mem_iff_getElem.mp ((inOrder (sl s)).mpr ⟨s, hs, rfl⟩)
      exact List.mem_map.mpr ⟨(sl s, p), by
        rw [Array.toList_zipIdx]; exact List.mem_zipIdx_iff_getElem?.mpr (by simp; rw [Array.getElem?_eq_getElem hp, e]), rfl⟩
    have mem := setFold_mem qsorts.size _ (Array.replicate qsorts.size 0) _ (by simp) small hin
    obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (Array.mem_def.mpr mem)
    exact ⟨lt, qv s hs _ lt eq.symm⟩
  · obtain ⟨s, hs, e⟩ := (inOrder order[j]).mp (Array.getElem_mem hj)
    exact ⟨s, hs, qv s hs j hj e.symm⟩

/-! ### The shape of the listed terms -/

theorem unwrapList_spec (w : Nat) : ∀ (n : Nat) (d : D y) (cs : List (D y)),
    unwrapList w n d = some cs → d = spineD w cs ∧ cs.length = n := by
  intro n
  induction n with
  | zero =>
    intro d cs h
    cases d with
    | free f args =>
      cases args with
      | nil =>
        simp only [unwrapList] at h
        split at h
        · next e => cases h; subst e; exact ⟨rfl, rfl⟩
        · cases h
      | cons a rest => cases rest <;> simp [unwrapList] at h
    | _ => simp [unwrapList] at h
  | succ n ih =>
    intro d cs h
    cases d with
    | free f args =>
      match args, h with
      | [a, rest], h =>
        simp only [unwrapList] at h
        split at h
        · next e =>
          obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl, hl⟩ := ih rest cs' h'
          subst e
          exact ⟨rfl, by simp [hl]⟩
        · cases h
      | [], h => simp [unwrapList] at h
      | [_], h => simp [unwrapList] at h
      | _ :: _ :: _ :: _, h => simp [unwrapList] at h
    | _ => simp [unwrapList] at h

theorem components_spec {w n : Nat} {d : D y} {cs : List (D y)} (h : components w n d = some cs) :
    d = wrapD w cs ∧ cs.length = n := by
  match d, h with
  | .free f [c], h =>
    simp only [components] at h
    split at h
    · next e =>
      obtain ⟨rfl, hl⟩ := unwrapList_spec w n c cs h
      subst e
      exact ⟨rfl, hl⟩
    · cases h
  | .var _, h | .atom _, h | .comm _ _ _, h | .ac _ _, h => simp [components] at h
  | .free _ [], h | .free _ (_ :: _ :: _), h => simp [components] at h

theorem vars_spineD (w : Nat) : ∀ cs : List (D y), (spineD w cs).vars = cs.flatMap Dag.vars
  | [] => by simp [spineD, Dag.vars_free]
  | c :: cs => by
    show (Dag.free (w + 1) [c, spineD w cs]).vars = _
    rw [Dag.vars_free]
    simp [vars_spineD w cs]

theorem vars_wrapD (w : Nat) (cs : List (D y)) : (wrapD w cs).vars = cs.flatMap Dag.vars := by
  simp [wrapD, Dag.vars_free, vars_spineD]

theorem wf_spineD (w : Nat) : ∀ cs : List (D y), (spineD w cs).Wf →
    (Sig y).arity (w + 2) = 0 ∧ (0 < cs.length → (Sig y).arity (w + 1) = 2) ∧ ∀ c ∈ cs, c.Wf
  | [], h => by
    simp only [spineD, List.foldr_nil, Dag.Wf] at h
    exact ⟨h.1.symm, by simp, by simp⟩
  | c :: cs, h => by
    have h' : (Dag.free (w + 1) [c, spineD w cs]).Wf := h
    simp only [Dag.Wf, List.mem_cons, forall_eq_or_imp] at h'
    obtain ⟨h0, h2, rest⟩ := wf_spineD w cs h'.2.2.1
    refine ⟨h0, fun _ => h'.1.symm, ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h'.2.1
    · exact rest d hd

theorem wf_wrapD (w : Nat) (cs : List (D y)) (h : (wrapD w cs).Wf) :
    (Sig y).arity w = 1 ∧ (Sig y).arity (w + 2) = 0 ∧ (0 < cs.length → (Sig y).arity (w + 1) = 2) ∧
      ∀ c ∈ cs, c.Wf := by
  simp only [wrapD, Dag.Wf, List.mem_singleton, forall_eq] at h
  exact ⟨h.1.symm, wf_spineD w cs h.2⟩

theorem sortedProducts_of_hasSort {s : Signature} {P : s.ACSym → Prop} {t : Term s} {S : SortId}
    (h : HasSort t S) : SortedProducts P t := by
  induction h with
  | var => trivial
  | atom => trivial
  | free f args _ ih => exact ih
  | comm f a b _ _ ia ib => exact ⟨ia, ib⟩
  | ac f a b ha hb ia ib => exact ⟨fun _ => .ac f a b ha hb, ia, ib⟩
  | widen _ _ ih => exact ih

theorem sortedProducts_wrapT {P : (Sig y).ACSym → Prop} (w : Nat) (xs : List (Term (Sig y)))
    (h : ∀ x ∈ xs, SortedProducts P x) : SortedProducts P (wrapT w xs) := by
  have dflt : SortedProducts P (Dag.dflt : Term (Sig y)) := trivial
  have spine : ∀ xs : List (Term (Sig y)), (∀ x ∈ xs, SortedProducts P x) → SortedProducts P (spineT w xs) := by
    intro xs
    induction xs with
    | nil => intro _ i; simpa using dflt
    | cons x xs ih =>
      intro h i
      show SortedProducts P ([x, spineT w xs].getD i.val Dag.dflt)
      match i.val with
      | 0 => simpa using h x List.mem_cons_self
      | 1 => simpa using ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      | _ + 2 => simpa using dflt
  intro i
  show SortedProducts P ([spineT w xs].getD i.val Dag.dflt)
  match i.val with
  | 0 => simpa using spine xs h
  | _ + 1 => simpa using dflt

/-! ### Rule left sides have no wrapper at the top -/

theorem root_free_lt [Interrupt] {lay : Layout} {th : Theory lay.syms} (g : th.Good)
    (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    (inert : ∀ e ∈ th.eqs, ∀ f, topKey e.lhs = some (0, f) → f < lay.wrap) :
    ∀ f x b, ruleRoot th.rules (.free f x) b → f < lay.wrap := by
  intro f x b ⟨r, hr, σ, ha, _⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  have he' : e ∈ th.eqs := Array.mem_def.mpr he
  obtain ⟨k, hk, _⟩ := indexed e he'
  have wf := (g.eqs e he').lhs
  have top := inert e he'
  simp only [Eqn.rule, Substitution.apply] at ha
  revert ha hk wf top
  cases e.lhs with
  | var i => intro _ hk; simp [topKey] at hk
  | atom a => intro _ hk; simp [topKey] at hk
  | free f' args =>
    intro ha _ _ top
    rw [Dag.eval_free, Term.subst] at ha
    cases ha
    exact top f rfl
  | comm f' a c => intro ha; rw [Dag.eval_comm, Term.subst] at ha; cases ha
  | ac f' args =>
    intro ha _ wf
    simp only [Dag.Wf] at wf
    match args, wf.1 with
    | [], h => simp at h
    | [_], h => simp at h
    | a :: c :: rest, _ =>
      rw [Dag.eval_ac] at ha
      simp only [List.map_cons, Dag.product_cons_cons, Term.subst] at ha
      cases ha

/-! ### Variables of values -/

theorem occurs_fold {s : Signature} (f : s.ACSym) {x : Variable} :
    ∀ (t : Term s) (ts : List (Term s)) (u : Term s), u ∈ t :: ts → u.Occurs x →
      (ACRepresentation.fold f t ts).Occurs x
  | t, [], u, hu, o => by rw [List.mem_singleton.mp hu] at o; exact o
  | t, v :: vs, u, hu, o => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl o
    · exact Or.inr (occurs_fold f v vs u hu o)

theorem occurs_eval {s : Signature} {ρ : Nat → Term s} {x : Variable} {i : Nat} (hi : ρ i = .var x) :
    ∀ d : Dag s, d.Wf → i ∈ d.vars → (Dag.eval ρ d).Occurs x := by
  intro d
  induction d using Dag.induct' with
  | var j =>
    intro _ h
    simp [Dag.vars] at h
    subst h
    rw [Dag.eval_var, hi]
    rfl
  | atom a => intro _ h; simp [Dag.vars] at h
  | free f args ih =>
    intro wf h
    simp only [Dag.Wf] at wf
    rw [Dag.vars_free, List.mem_flatMap] at h
    obtain ⟨d, hd, hid⟩ := h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    rw [Dag.eval_free]
    refine ⟨⟨k, wf.1 ▸ hk⟩, ?_⟩
    simp only
    rw [Dag.getD_map_eval ρ args k hk]
    exact ih _ hd (wf.2 _ hd) hid
  | comm f a b ia ib =>
    intro wf h
    simp only [Dag.Wf] at wf
    simp only [Dag.vars, List.mem_append] at h
    rw [Dag.eval_comm]
    rcases h with h | h
    · exact Or.inl (ia wf.1 h)
    · exact Or.inr (ib wf.2 h)
  | ac f args ih =>
    intro wf h
    simp only [Dag.Wf] at wf
    rw [Dag.vars_ac, List.mem_flatMap] at h
    obtain ⟨d, hd, hid⟩ := h
    rw [Dag.eval_ac]
    have ne : args ≠ [] := by rintro rfl; simp at wf
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
    simp only [List.map_cons, Dag.product]
    exact occurs_fold f _ _ _ (List.mem_map_of_mem (f := Dag.eval ρ) hd) (ih d hd (wf.2 d hd) hid)

/-! ### Valuations of the slots of a variant and substitutions -/

/-- The substitution that gives the variable `base + k` of each slot `k` of `v`
the value `κ k`. -/
def subOf (v : Variant y) (κ : Nat → Term (Sig y)) (hκ : ∀ k, HasSort (κ k) (v.sortFn k)) :
    Substitution (Sig y) where
  image x := if x ∈ (List.range v.sorts.size).map (fun k => (⟨base + k, v.sortFn k⟩ : Variable))
    then κ (x.id - base) else .var x
  support := (List.range v.sorts.size).map fun k => ⟨base + k, v.sortFn k⟩
  outside x h := by simp only [h, ite_false]
  sorted x := by
    split
    · next h =>
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      simpa using hκ k
    · exact .var x

theorem subOf_eval {v : Variant y} {κ : Nat → Term (Sig y)} {hκ : ∀ k, HasSort (κ k) (v.sortFn k)}
    {d : D y} (hd : d.Wf) (within : ∀ k ∈ d.vars, k < v.sorts.size) :
    (subOf v κ hκ).apply (Dag.eval (slotTerm v) d) = Dag.eval κ d := by
  rw [Substitution.apply, Dag.eval_subst _ _ d hd]
  apply Dag.eval_congr
  intro k hk
  have : (⟨base + k, v.sortFn k⟩ : Variable) ∈ (List.range v.sorts.size).map
      (fun k => (⟨base + k, v.sortFn k⟩ : Variable)) := List.mem_map.mpr ⟨k, List.mem_range.mpr (within k hk), rfl⟩
  simp only [slotTerm, Term.subst, subOf, this, ite_true, Nat.add_sub_cancel_left]

theorem apply_eval_slot (δ : Substitution (Sig y)) (v : Variant y) {d : D y} (hd : d.Wf) :
    δ.apply (Dag.eval (slotTerm v) d) = Dag.eval (fun k => δ.apply (slotTerm v k)) d :=
  Dag.eval_subst _ _ d hd

theorem slot_sorted (δ : Substitution (Sig y)) (v : Variant y) (k : Nat) :
    HasSort (δ.apply (slotTerm v k)) (v.sortFn k) :=
  δ.sorted _

/-! ### What `fits` checks -/

/-- What `fits` checks of a listed variant, as propositions. -/
structure Fit [Interrupt] (lay : Layout) (th : Theory lay.syms) (fuel n : Nat) (order : Array Nat)
    (qroot : D lay.syms) (v : Variant lay.syms) : Prop where
  term_wf : v.term.Wf
  subst_wf : ∀ d ∈ v.subst, d.Wf
  term_in : ∀ k ∈ v.term.vars, k < v.sorts.size
  subst_in : ∀ d ∈ v.subst, ∀ k ∈ d.vars, k < v.sorts.size
  covered : ∀ k ∈ v.term.vars, ∃ d ∈ v.subst, k ∈ d.vars
  size : v.subst.size = order.size
  comps : ∃ cs, components lay.wrap n v.term = some cs ∧ ∀ c ∈ cs, prodsOk th v.sortFn c = true
  reach : nf th v.sortFn fuel (norm th.rt.vranks (fun j => v.sorts[j]?)
    (subst (fun j => v.subst.getD j (.var 0)) qroot)) = some v.term

theorem ms_ofSort {m : MS} (ht : m ≠ .top) (hk : m ≠ .kind) : ∃ S, m = MS.ofSort S := by
  cases m
  · exact ⟨.pub, rfl⟩
  · exact ⟨.fresh, rfl⟩
  · exact ⟨.msg, rfl⟩
  · exact ⟨.node, rfl⟩
  · exact ⟨.nat, rfl⟩
  · exact absurd rfl ht
  · exact absurd rfl hk

theorem fits_spec [Interrupt] {lay : Layout} {th : Theory lay.syms} {fuel n : Nat} {qsorts : Array SortId}
    {order : Array Nat} {qroot : D lay.syms} {v : Variant lay.syms}
    (h : fits lay th fuel n qsorts order qroot v = true) : Fit lay th fuel n order qroot v := by
  simp only [fits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, h8⟩, h9⟩ := h
  refine ⟨wfD_sound _ h1, fun d hd => wfD_sound _ (Array.all_eq_true'.mp h2 d hd), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h3
  · intro d hd
    simpa using Array.all_eq_true'.mp h4 d hd
  · intro k hk
    obtain ⟨d, hd, hc⟩ := Array.any_eq_true'.mp (List.all_eq_true.mp h5 k hk)
    exact ⟨d, hd, by simpa using hc⟩
  · simpa using h6
  · split at h8
    · next cs hcs =>
      exact ⟨cs, hcs, fun c hc => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h8 c hc)).2⟩
    · cases h8
  · simpa using h9

theorem headsLhs_of {th : Theory y} {f : Nat} (h : LhsHead th f) : headsLhs th f = true := by
  obtain ⟨e, he, ps, hl⟩ := h
  exact Array.any_eq_true'.mpr ⟨e, he, by simp [hl]⟩

theorem sortedProducts_fold_of {P : (Sig y).ACSym → Prop} {f : (Sig y).ACSym} (hf : ¬ P f) :
    ∀ (t : Term (Sig y)) (ts : List (Term (Sig y))), SortedProducts P t → (∀ u ∈ ts, SortedProducts P u) →
      SortedProducts P (ACRepresentation.fold f t ts)
  | _, [], ht, _ => ht
  | _, u :: us, ht, hs =>
    ⟨fun h => absurd h hf, ht, sortedProducts_fold_of hf u us (hs u List.mem_cons_self)
      fun z hz => hs z (List.mem_cons_of_mem _ hz)⟩

/-- An instance, by values of their sorts, of a dag that `prodsOk` accepts has
its products of the operators at the top of left sides sorted. -/
theorem prodsOk_sound {th : Theory y} (hy : y.Sorted) {vs : Nat → SortId} {ρ : Nat → Term (Sig y)}
    (hρ : ∀ i, HasSort (ρ i) (vs i)) (d : D y) (h : prodsOk th vs d = true) :
    SortedProducts (LhsHead th) (Dag.eval ρ d) := by
  induction d using Dag.induct' with
  | var i => rw [Dag.eval_var]; exact sortedProducts_of_hasSort (hρ i)
  | atom a => rw [Dag.eval_atom]; trivial
  | free f args ih =>
    rw [prodsOk] at h
    rw [Dag.eval_free]
    intro i
    show SortedProducts _ ((args.map (Dag.eval ρ)).getD i.val Dag.dflt)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ha : args[i.val]? with
    | none => trivial
    | some a =>
      have mem := List.mem_of_getElem? ha
      have := List.all_eq_true.mp h ⟨a, mem⟩ (List.mem_attach _ _)
      exact ih a mem this
  | comm f a b ia ib =>
    rw [prodsOk, Bool.and_eq_true] at h
    rw [Dag.eval_comm]
    exact ⟨ia h.1, ib h.2⟩
  | ac f args ih =>
    rw [prodsOk, Bool.and_eq_true] at h
    obtain ⟨top, each⟩ := h
    have kids : ∀ a ∈ args, SortedProducts (LhsHead th) (Dag.eval ρ a) := fun a mem =>
      ih a mem (List.all_eq_true.mp each ⟨a, mem⟩ (List.mem_attach _ _))
    by_cases hf : LhsHead th f
    · rw [headsLhs_of hf, Bool.not_true, Bool.false_or] at top
      split at top
      · cases top
      · cases top
      · next m ht hk =>
        obtain ⟨S, hS⟩ := ms_ofSort ht hk
        exact sortedProducts_of_hasSort (msortW_sound hy hρ (.ac f args) S hS)
    · rw [Dag.eval_ac]
      cases args with
      | nil => trivial
      | cons a rest =>
        rw [List.map_cons]
        exact sortedProducts_fold_of hf _ _ (kids a List.mem_cons_self) fun u hu => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
          exact kids b (List.mem_cons_of_mem _ hb)

/-! ### Unpacking instances and members -/

theorem inst_unpack {a b : Variant y} (h : a.tuple.Inst b.tuple) (ρ : Nat → Term (Sig y))
    (hρ : ∀ j, HasSort (ρ j) (b.sortFn j)) :
    ∃ κ : Nat → Term (Sig y), (∀ j, HasSort (κ j) (a.sortFn j)) ∧
      EquivB (Dag.eval κ a.term) (Dag.eval ρ b.term) ∧
      ∀ j (ha : j < a.subst.size) (hb : j < b.subst.size),
        EquivB (Dag.eval κ a.subst[j]) (Dag.eval ρ b.subst[j]) := by
  obtain ⟨_, f⟩ := h
  obtain ⟨κ, hκ, eqs⟩ := f ρ hρ
  refine ⟨κ, hκ, ?_, fun j ha hb => ?_⟩
  · have := eqs 0 (by simp [Variant.tuple, Tuple.make]; omega)
    simp only [Variant.tuple, Tuple.make] at this
    rw [Array.getElem_append_left (by simp), Array.getD_eq_getD_getElem?,
      Array.getElem?_append_left (by simp)] at this
    simpa using this
  · have := eqs (j + 1) (by simp [Variant.tuple, Tuple.make]; omega)
    simp only [Variant.tuple, Tuple.make] at this
    rw [Array.getElem_append_right (by simp), Array.getD_eq_getD_getElem?,
      Array.getElem?_append_right (by simp)] at this
    simpa [hb] using this

theorem mem_out {α : Type} {out : Array α} {v : α} (h : v ∈ out.toList) : ∃ i : Fin out.size, out[i] = v := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
  exact ⟨⟨k, by simpa using hk⟩, by simpa using e⟩

theorem both_ofFn {α β : Type} {R : α → β → Prop} {n : Nat} {f : Fin n → α} {g : Fin n → β}
    (h : Both R (List.ofFn f) (List.ofFn g)) (a : Fin n) : R (f a) (g a) := by
  simpa using h.get a.val (by simp) (by simp)

theorem replace_eq_set {n : Nat} (f : Fin n → Term (Sig y)) (j : Fin n) (u : Term (Sig y)) (a : Fin n) :
    TupleNarrowingFrontier.replace f j u a = ((List.ofFn f).set j.val u)[a.val]'(by simp) := by
  simp only [TupleNarrowingFrontier.replace, List.getElem_set, List.getElem_ofFn, Fin.ext_iff]
  by_cases e : a.val = j.val
  · simp [e]
  · simp [e, Ne.symm e]

/-- The shape of a listed variant that `fits` accepted. -/
theorem fit_shape [Interrupt] {lay : Layout} {th : Theory lay.syms} {fuel n : Nat} {order : Array Nat}
    {qroot : D lay.syms} {v : Variant lay.syms} (F : Fit lay th fuel n order qroot v) :
    ∃ cs, v.term = wrapD lay.wrap cs ∧ cs.length = n ∧ (Sig lay.syms).arity lay.wrap = 1 ∧
      (Sig lay.syms).arity (lay.wrap + 2) = 0 ∧ (0 < n → (Sig lay.syms).arity (lay.wrap + 1) = 2) ∧
      (∀ c ∈ cs, c.Wf ∧ (∀ k ∈ c.vars, k < v.sorts.size) ∧ prodsOk th v.sortFn c = true) ∧
      List.ofFn (valuesOf lay.wrap n v) = cs.map (Dag.eval (slotTerm v)) := by
  obtain ⟨cs, hcs, sorted⟩ := F.comps
  obtain ⟨e, hl⟩ := components_spec hcs
  have wf := F.term_wf
  rw [e] at wf
  obtain ⟨h1, h0, h2, cwf⟩ := wf_wrapD _ _ wf
  refine ⟨cs, e, hl, h1, h0, hl ▸ h2, fun c hc => ⟨cwf c hc, fun k hk => F.term_in k ?_, sorted c hc⟩, ?_⟩
  · rw [e, vars_wrapD]; exact List.mem_flatMap.mpr ⟨c, hc, hk⟩
  · apply List.ext_getElem (by simp [hl])
    intro a h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, valuesOf, hcs, Option.getD_some,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2), Option.getD_some]

/-! ### Reached, start and descent -/

/-- The values of each listed variant are reached from the query under its bindings. -/
theorem gen_reached [Interrupt] {lay : Layout} {th : Theory lay.syms} (g : th.Good)
    (nr : ∀ f x b, ruleRoot th.rules (.free f x) b → f < lay.wrap)
    {args : List (D lay.syms)} (argsWf : ∀ a ∈ args, a.Wf)
    {qsorts : Array SortId} {qnames : Array Nat} {fuel : Nat} {out : Array (Variant lay.syms)}
    {order : Array Nat} {qroot : D lay.syms} {jOf : Nat → Nat}
    (Q1 : ∀ μ, EquivB (Dag.eval μ qroot) (Dag.eval (fun s => μ (jOf s)) (wrapArgs lay args)))
    (Q2 : ∀ s ∈ (wrapArgs lay args).vars, jOf s < order.size ∧ qvar qsorts qnames order (jOf s) = rawVar s)
    (F : ∀ i : Fin out.size, Fit lay th fuel args.length order qroot out[i])
    (σ : Fin out.size → Substitution (Sig lay.syms))
    (agree : ∀ (i : Fin out.size) (j : Nat) (hj : j < out[i].subst.size),
      EquivB ((σ i).image (qvar qsorts qnames order j)) (Dag.eval (slotTerm out[i]) out[i].subst[j])) :
    ∀ p ∈ (List.ofFn fun i : Fin out.size => (⟨σ i, valuesOf lay.wrap args.length out[i]⟩ : Point _ _)),
      ∀ a : Fin args.length, Reduces (ruleRoot th.rules) (p.assignment.apply (Dag.eval rawTerm args[a]))
        (p.value a) := by
  intro p hp a
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  show Reduces _ ((σ i).apply (Dag.eval rawTerm args[a])) (valuesOf lay.wrap args.length (out[i]'i.2) a)
  obtain ⟨cs, he, hl, h1, h0, h2, hc, hvals⟩ := fit_shape (F i)
  have red := nf_sound g (ρ := slotTerm (out[i]'i.2)) (fun j => .var _) fuel _ _ (F i).reach
  have e1 := eval_norm th.rt.vranks (fun j => (out[i]'i.2).sorts[j]?) (slotTerm (out[i]'i.2))
    (subst (fun j => (out[i]'i.2).subst.getD j (.var 0)) qroot)
  rw [eval_subst] at e1
  have e2 := Q1 (fun j => Dag.eval (slotTerm (out[i]'i.2)) ((out[i]'i.2).subst.getD j (.var 0)))
  rw [show wrapArgs lay args = wrapD lay.wrap args from rfl, eval_wrapD] at e2
  have e3 : EquivB (Dag.eval (fun s => Dag.eval (slotTerm (out[i]'i.2)) ((out[i]'i.2).subst.getD (jOf s) (.var 0)))
      (wrapD lay.wrap args)) (Dag.eval (fun s => (σ i).image (rawVar s)) (wrapD lay.wrap args)) := by
    apply Dag.eval_equiv
    intro s hs
    obtain ⟨lt, eq⟩ := Q2 s hs
    have lt' : jOf s < (out[i]'i.2).subst.size := (F i).size ▸ lt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt', Option.getD_some, ← eq]
    exact (agree i (jOf s) lt').symm
  rw [eval_wrapD, eval_wrapD] at e3
  have qi : args.map (Dag.eval fun s => (σ i).image (rawVar s)) =
      List.ofFn (fun a : Fin args.length => (σ i).apply (Dag.eval rawTerm args[a])) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    rw [Substitution.apply, Dag.eval_subst _ _ _ (argsWf _ (List.getElem_mem _))]
    rfl
  rw [qi] at e3
  have total : Reduces (ruleRoot th.rules)
      (wrapT lay.wrap (List.ofFn (fun a : Fin args.length => (σ i).apply (Dag.eval rawTerm args[a]))))
      (wrapT lay.wrap (cs.map (Dag.eval (slotTerm (out[i]'i.2))))) := by
    rw [he, eval_wrapD] at red
    exact (Reduces.basis (e3.symm.trans (e2.symm.trans e1.symm))).trans red
  obtain ⟨ys, hys, both⟩ := (reduces_wrap_inv nr h1 h0 total).2 _ (by simpa using h2) rfl
  have := wrapT_inj h1 (by rw [List.length_map, hl]; exact h2) hys
  rw [← this, ← hvals] at both
  exact both_ofFn both a

/-- A listed variant subsumes the identity on the query variables. -/
theorem gen_start [Interrupt] {lay : Layout} {th : Theory lay.syms} {args : List (D lay.syms)}
    {qsorts : Array SortId} {qnames : Array Nat} {fuel : Nat} {out : Array (Variant lay.syms)}
    {order : Array Nat} {qroot : D lay.syms} {r : Variant lay.syms}
    (hrz : r.subst.size = order.size) (hrv : ∀ j (h : j < r.subst.size), r.subst[j] = .var j)
    (hrs : ∀ j < order.size, r.sortFn j = qsorts.getD (order.getD j 0) .msg)
    (rin : ∃ v ∈ out.toList, v.tuple.Inst r.tuple)
    (F : ∀ i : Fin out.size, Fit lay th fuel args.length order qroot out[i])
    (keyq : ∀ x ∈ keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i]),
      ∃ j < order.size, x = qvar qsorts qnames order j)
    (σ : Fin out.size → Substitution (Sig lay.syms))
    (agree : ∀ (i : Fin out.size) (j : Nat) (hj : j < out[i].subst.size),
      EquivB ((σ i).image (qvar qsorts qnames order j)) (Dag.eval (slotTerm out[i]) out[i].subst[j])) :
    ∃ m ∈ (List.ofFn fun i : Fin out.size => (⟨σ i, valuesOf lay.wrap args.length out[i]⟩ : Point _ _)),
      ∃ θ : Substitution (Sig lay.syms), ∀ k : VariantJoin.Key (keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i])),
        EquivB (.var k.val) (θ.apply (m.assignment.image k.val)) := by
  obtain ⟨v, vout, inst⟩ := rin
  obtain ⟨m, hm⟩ := mem_out vout
  rw [← hm] at inst
  obtain ⟨κ, hκ, _, hsub⟩ := inst_unpack inst (fun j => .var ⟨(qvar qsorts qnames order j).id, r.sortFn j⟩)
    (fun j => .var _)
  refine ⟨_, List.mem_ofFn.mpr ⟨m, rfl⟩, subOf (out[m]'m.2) κ hκ, fun k => ?_⟩
  obtain ⟨j, hj, hk⟩ := keyq k.val k.property
  show EquivB (.var k.val) ((subOf (out[m]'m.2) κ hκ).apply ((σ m).image k.val))
  rw [hk]
  have hjm : j < (out[m]'m.2).subst.size := (F m).size ▸ hj
  have a1 : EquivB ((subOf (out[m]'m.2) κ hκ).apply ((σ m).image (qvar qsorts qnames order j)))
      ((subOf (out[m]'m.2) κ hκ).apply (Dag.eval (slotTerm (out[m]'m.2)) (out[m]'m.2).subst[j])) := (agree m j hjm).subst _
  rw [subOf_eval ((F m).subst_wf _ (Array.getElem_mem hjm)) ((F m).subst_in _ (Array.getElem_mem hjm))] at a1
  have hjr : j < r.subst.size := hrz ▸ hj
  have a2 := hsub j hjm hjr
  rw [hrv j hjr, Dag.eval_var] at a2
  have a3 : (⟨(qvar qsorts qnames order j).id, r.sortFn j⟩ : Variable) = qvar qsorts qnames order j := by
    rw [hrs j hj]; rfl
  rw [a3] at a2
  exact a2.symm.trans a1.symm

/-- An instance of a listed variant with normal images whose values are not
all normal descends to a listed variant. -/
theorem gen_descends [Interrupt] {lay : Layout} {th : Theory lay.syms} (g : th.Good)
    (nr : ∀ f x b, ruleRoot th.rules (.free f x) b → f < lay.wrap) {args : List (D lay.syms)}
    {qsorts : Array SortId} {qnames : Array Nat} {fuel : Nat} {out : Array (Variant lay.syms)}
    {order : Array Nat} {qroot : D lay.syms} {seen : List (Variant lay.syms)}
    (outseen : ∀ v ∈ out.toList, v ∈ seen)
    (cover : ∀ c ∈ seen, ∃ v ∈ out.toList, v.tuple.Inst c.tuple ∧
      (NarrowGood v → ∃ kids : Array (Variant lay.syms), NarrowDescent th v kids ∧ ∀ k ∈ kids.toList, k ∈ seen))
    (F : ∀ i : Fin out.size, Fit lay th fuel args.length order qroot out[i])
    (keyq : ∀ x ∈ keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i]),
      ∃ j < order.size, x = qvar qsorts qnames order j)
    (qkey : ∀ j < order.size,
      qvar qsorts qnames order j ∈ keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i]))
    (σ : Fin out.size → Substitution (Sig lay.syms))
    (agree : ∀ (i : Fin out.size) (j : Nat) (hj : j < out[i].subst.size),
      EquivB ((σ i).image (qvar qsorts qnames order j)) (Dag.eval (slotTerm out[i]) out[i].subst[j])) :
    ∀ p ∈ (List.ofFn fun i : Fin out.size => (⟨σ i, valuesOf lay.wrap args.length out[i]⟩ : Point _ _)),
      ∀ δ : Substitution (Sig lay.syms),
      (∀ k : VariantJoin.Key (keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i])),
        Normal (ruleRoot th.rules) (δ.apply (p.assignment.image k.val))) →
      (¬ ∀ i, Normal (ruleRoot th.rules) (δ.apply (p.value i))) →
      MaudeVariantsClosure.Descends th.rules (fun i : Fin args.length => Dag.eval rawTerm args[i])
        (List.ofFn fun i : Fin out.size => (⟨σ i, valuesOf lay.wrap args.length out[i]⟩ : Point _ _)) p δ := by
  intro p hp δ hnorm hred
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have mi : (out[i]'i.2) ∈ out.toList := by simp
  obtain ⟨v1, v1out, inst, kidsOf⟩ := cover _ (outseen _ mi)
  obtain ⟨i1, hi1⟩ := mem_out v1out
  subst hi1
  obtain ⟨cs, he, hl, h1, h0, h2, hc, hvals⟩ := fit_shape (F i)
  obtain ⟨cs1, he1, _, _, _, _, hc1, _⟩ := fit_shape (F i1)
  obtain ⟨κ, hκ, eT, eS⟩ := inst_unpack inst (fun k => δ.apply (slotTerm (out[i]'i.2) k)) (slot_sorted δ (out[i]'i.2))
  have good : NarrowGood (out[i1]'i1.2) := ⟨(F i1).term_wf, (F i1).subst_wf, (F i1).covered⟩
  obtain ⟨kids, desc, hkids⟩ := kidsOf good
  have hV : List.ofFn (fun a => δ.apply (valuesOf lay.wrap args.length (out[i]'i.2) a)) =
      cs.map (Dag.eval fun k => δ.apply (slotTerm (out[i]'i.2) k)) := by
    rw [show (fun a => δ.apply (valuesOf lay.wrap args.length (out[i]'i.2) a)) =
      δ.apply ∘ valuesOf lay.wrap args.length (out[i]'i.2) from rfl, ← List.map_ofFn, hvals, List.map_map]
    apply List.map_congr_left
    intro c hcm
    exact apply_eval_slot δ (out[i]'i.2) (hc c hcm).1
  have tV : Dag.eval (fun k => δ.apply (slotTerm (out[i]'i.2) k)) (out[i]'i.2).term =
      wrapT lay.wrap (List.ofFn fun a => δ.apply (valuesOf lay.wrap args.length (out[i]'i.2) a)) := by
    rw [he, eval_wrapD, hV]
  rw [tV] at eT
  have nb : ∀ d ∈ (out[i1]'i1.2).subst, Normal (ruleRoot th.rules) (Dag.eval κ d) := by
    intro d hd
    obtain ⟨j, hj1, rfl⟩ := Array.getElem_of_mem hd
    have hjo : j < order.size := (F i1).size ▸ hj1
    have hji : j < (out[i]'i.2).subst.size := (F i).size ▸ hjo
    have n0 : Normal (ruleRoot th.rules) (δ.apply ((σ i).image (qvar qsorts qnames order j))) :=
      hnorm ⟨_, qkey j hjo⟩
    have c1 : EquivB (δ.apply ((σ i).image (qvar qsorts qnames order j)))
        (δ.apply (Dag.eval (slotTerm (out[i]'i.2)) (out[i]'i.2).subst[j])) := (agree i j hji).subst _
    rw [apply_eval_slot δ (out[i]'i.2) ((F i).subst_wf _ (Array.getElem_mem hji))] at c1
    exact (normal_equiv _ (c1.trans (eS j hj1 hji).symm)).mp n0
  have sp : SortedProducts (LhsHead th) (Dag.eval κ (out[i1]'i1.2).term) := by
    rw [he1, eval_wrapD]
    apply sortedProducts_wrapT
    intro x hx
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx
    exact prodsOk_sound g.sorted hκ c (hc1 c hcm).2.2
  have nn : ¬ Normal (ruleRoot th.rules) (Dag.eval κ (out[i1]'i1.2).term) := by
    rw [normal_equiv _ eT]
    intro hn'
    apply hred
    intro a u st
    exact hn' _ (stepModulo_wrap_lift h1 h0 _ (by simpa using h2) a.val (by simp) (u := u) (by simpa using st))
  obtain ⟨k, hk, u, step, η, hη, ksize, kb, kred⟩ := desc κ hκ nb sp nn
  have step' : StepModulo (ruleRoot th.rules)
      (wrapT lay.wrap (List.ofFn fun a => δ.apply (valuesOf lay.wrap args.length (out[i]'i.2) a))) u := by
    obtain ⟨a', b', ea, st, eb⟩ := step
    exact ⟨a', b', eT.symm.trans ea, st, eb⟩
  obtain ⟨j, hj, u', st', ys, rfl, hys⟩ := stepModulo_wrap nr h1 h0 _ (by simpa using h2) step'
  obtain ⟨v2, v2out, inst2, -⟩ := cover k (hkids k hk)
  obtain ⟨i2, hi2⟩ := mem_out v2out
  subst hi2
  obtain ⟨κ', hκ', eT2, eS2⟩ := inst_unpack inst2 η hη
  obtain ⟨cs2, he2, hl2, _, _, _, hc2, hvals2⟩ := fit_shape (F i2)
  have total : Reduces (ruleRoot th.rules) (wrapT lay.wrap ys) (wrapT lay.wrap (cs2.map (Dag.eval κ'))) := by
    have := kred.trans (.basis eT2.symm)
    rwa [he2, eval_wrapD] at this
  have ysl : ys.length = args.length := by rw [← hys.length]; simp
  obtain ⟨zs, hzs, both⟩ := (reduces_wrap_inv nr h1 h0 total).2 ys (by rw [ysl]; exact h2) rfl
  have hz := wrapT_inj h1 (by rw [List.length_map, hl2]; exact h2) hzs
  have hV2 : List.ofFn (fun a => (subOf (out[i2]'i2.2) κ' hκ').apply (valuesOf lay.wrap args.length (out[i2]'i2.2) a)) =
      cs2.map (Dag.eval κ') := by
    rw [show (fun a => (subOf (out[i2]'i2.2) κ' hκ').apply (valuesOf lay.wrap args.length (out[i2]'i2.2) a)) =
      (subOf (out[i2]'i2.2) κ' hκ').apply ∘ valuesOf lay.wrap args.length (out[i2]'i2.2) from rfl, ← List.map_ofFn, hvals2,
      List.map_map]
    apply List.map_congr_left
    intro c hcm
    exact subOf_eval (hc2 c hcm).1 (hc2 c hcm).2.1
  rw [← hz, ← hV2] at both
  have all := Both.comp (R := EquivB) (S := Reduces (ruleRoot th.rules)) (T := Reduces (ruleRoot th.rules))
    (fun _ _ _ a b => Reduces.trans (.basis a) b) hys both
  have hjn : j < args.length := by simpa using hj
  show ∃ j u, _
  refine ⟨⟨j, hjn⟩, u', by simpa using st', _, List.mem_ofFn.mpr ⟨i2, rfl⟩, subOf (out[i2]'i2.2) κ' hκ', ?_, ?_⟩
  · intro x
    obtain ⟨jj, hjo, hx⟩ := keyq x.val x.property
    show EquivB (δ.apply ((σ i).image x.val)) ((subOf (out[i2]'i2.2) κ' hκ').apply ((σ i2).image x.val))
    rw [hx]
    have hi : jj < (out[i]'i.2).subst.size := (F i).size ▸ hjo
    have hi1' : jj < (out[i1]'i1.2).subst.size := (F i1).size ▸ hjo
    have hk' : jj < k.subst.size := ksize ▸ hi1'
    have hi2' : jj < (out[i2]'i2.2).subst.size := (F i2).size ▸ hjo
    have c1 : EquivB (δ.apply ((σ i).image (qvar qsorts qnames order jj)))
        (δ.apply (Dag.eval (slotTerm (out[i]'i.2)) (out[i]'i.2).subst[jj])) := (agree i jj hi).subst _
    rw [apply_eval_slot δ (out[i]'i.2) ((F i).subst_wf _ (Array.getElem_mem hi))] at c1
    have c5 : EquivB ((subOf (out[i2]'i2.2) κ' hκ').apply ((σ i2).image (qvar qsorts qnames order jj)))
        ((subOf (out[i2]'i2.2) κ' hκ').apply (Dag.eval (slotTerm (out[i2]'i2.2)) (out[i2]'i2.2).subst[jj])) := (agree i2 jj hi2').subst _
    rw [subOf_eval ((F i2).subst_wf _ (Array.getElem_mem hi2')) ((F i2).subst_in _ (Array.getElem_mem hi2'))] at c5
    exact c1.trans ((eS jj hi1' hi).symm.trans ((kb jj hi1' hk').trans ((eS2 jj hi2' hk').symm.trans c5.symm)))
  · intro a
    show Reduces _ (TupleNarrowingFrontier.replace
        (fun a => δ.apply (valuesOf lay.wrap args.length (out[i]'i.2) a)) ⟨j, hjn⟩ u' a)
      ((subOf (out[i2]'i2.2) κ' hκ').apply (valuesOf lay.wrap args.length (out[i2]'i2.2) a))
    rw [replace_eq_set]
    simpa using all.get a.val (by simp) (by simp)

theorem gen_reach [Interrupt] (narrowS : NarrowSpec) {lay : Layout} {th : Theory lay.syms} (g : th.Good)
    (coh : CoherentTh th) (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    (inert : ∀ e ∈ th.eqs, ∀ f, topKey e.lhs = some (0, f) → f < lay.wrap)
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (slots : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size)
    {args : List (D lay.syms)} (argsOk : ∀ a ∈ args, cleanD lay a = true ∧ a.Wf ∧ ∀ s ∈ a.vars, s % 8 ≤ 4)
    {qn : D lay.syms} {qsorts : Array SortId} {qnames : Array Nat}
    (hnum : numbered lay [wrapArgs lay args] = ([qn], qsorts, qnames))
    {fuel : Nat} {out : Array (Variant lay.syms)} {order : Array Nat} {st : SearchSt lay.syms}
    (hs : search th fuel fuel qsorts qnames qn = some (out, order, st))
    (narrowed : (st.folder.all fun e => e.expanded && e.listed) = true)
    (orphans : (st.orphans.all fun o => st.folder.any fun e => e.tup.subsumesChecked th.vr o) = true)
    (fit : out.all (fits lay th fuel args.length qsorts order (rootInput th qsorts qnames qn order)) = true)
    (σ : Fin out.size → Substitution (Sig lay.syms))
    (agree : ∀ (i : Fin out.size) (j : Nat) (hj : j < out[i].subst.size),
      EquivB ((σ i).image (qvar qsorts qnames order j)) (Dag.eval (slotTerm out[i]) out[i].subst[j])) :
    Reach th.rules (fun i : Fin args.length => Dag.eval rawTerm args[i])
      (List.ofFn fun i : Fin out.size => (⟨σ i, valuesOf lay.wrap args.length out[i]⟩ : Point _ _)) := by
  obtain ⟨Ok, empty, pres, spec⟩ := narrowS g coh indexed inj slots fuel
  obtain ⟨r, seen, hroot, rseen, outseen, cover⟩ := search_spec g empty pres hs narrowed orphans
  have cover' : ∀ c ∈ seen, ∃ v ∈ out.toList, v.tuple.Inst c.tuple ∧
      (NarrowGood v → ∃ kids : Array (Variant lay.syms), NarrowDescent th v kids ∧ ∀ k ∈ kids.toList, k ∈ seen) := by
    intro c hc
    obtain ⟨e, _, eout, inst, cache, kids, cache', ok, hn, hk⟩ := cover c hc
    exact ⟨e.v, eout, inst, fun good => ⟨kids, (spec cache _ kids cache' ok good hn).1, hk⟩⟩
  simp only [root] at hroot
  obtain ⟨term, -, hre⟩ := Option.map_eq_some_iff.mp hroot
  simp only [Prod.mk.injEq] at hre
  obtain ⟨hr, horder⟩ := hre
  rw [horder] at hr
  subst hr
  obtain ⟨jOf, Q1, Q2, Q3⟩ := query_spec (th := th) hnum horder.symm
  have F : ∀ i : Fin out.size, Fit lay th fuel args.length order (rootInput th qsorts qnames qn order) out[i] :=
    fun i => fits_spec (Array.all_eq_true'.mp fit _ (Array.getElem_mem i.isLt))
  have nr := root_free_lt g indexed inert
  have argsWf : ∀ a ∈ args, a.Wf := fun a ha => (argsOk a ha).2.1
  have keyq : ∀ x ∈ keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i]),
      ∃ j < order.size, x = qvar qsorts qnames order j := by
    intro x hx
    obtain ⟨t, ht, o⟩ := (observed _ x).mp hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨s, hs, os⟩ := Dag.eval_occurs rawTerm _ (argsWf _ (List.getElem_mem _)) o
    have hx' : x = rawVar s := os
    have hsw : s ∈ (wrapD lay.wrap args).vars := by
      rw [vars_wrapD]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hs⟩
    obtain ⟨lt, e⟩ := Q2 s hsw
    exact ⟨jOf s, lt, hx'.trans e.symm⟩
  have qkey : ∀ j < order.size,
      qvar qsorts qnames order j ∈ keysOf (fun i : Fin args.length => Dag.eval rawTerm args[i]) := by
    intro j hj
    obtain ⟨s, hs, e⟩ := Q3 j hj
    have hs' : s ∈ (wrapD lay.wrap args).vars := hs
    rw [vars_wrapD, List.mem_flatMap] at hs'
    obtain ⟨d, hd, hsd⟩ := hs'
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hd
    refine (observed _ _).mpr ⟨_, List.mem_ofFn.mpr ⟨⟨a, ha⟩, rfl⟩, ?_⟩
    rw [e]
    exact occurs_eval (ρ := rawTerm) (i := s) rfl _ (argsWf _ hd) hsd
  obtain ⟨v, vout, inst, -⟩ := cover' _ rseen
  refine ⟨gen_reached g nr argsWf Q1 Q2 F σ agree, gen_start (r := _) (by simp) (fun j h => by simp)
    (fun j hj => by simp [Variant.sortFn, Array.getD_eq_getD_getElem?, hj]) ⟨v, vout, inst⟩ F keyq σ agree,
    gen_descends g nr outseen cover' F keyq qkey σ agree⟩

end TamarinAlgebra.TheoryMaudeVariants
