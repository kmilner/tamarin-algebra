import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowRedex

/-!
# The reductions that build a child

`instNf` and `rebuildNf` follow rewrite steps of the theory, from the instance
and from the rebuilt term (`rebuild`).
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

theorem subst_free (θ : Nat → D y) (f : Nat) (args : List (D y)) :
    subst θ (.free f args) = .free f (args.map (subst θ)) := by
  rw [subst]; simp

theorem subst_ac (θ : Nat → D y) (f : Nat) (args : List (D y)) :
    subst θ (.ac f args) = .ac f (args.map (subst θ)) := by
  rw [subst]; simp

section
variable [Interrupt]

theorem top_sound {th : Theory y} (g : th.Good) {vs : Nat → SortId} {η : Nat → Term (Sig y)}
    (hη : ∀ j, HasSort (η j) (vs j)) {fuel : Nat} {t u : D y}
    (h : (match rewriteTop th vs t with
      | some u => nf th vs fuel u
      | none => some t) = some u) :
    Reduces (ruleRoot th.rules) (Dag.eval η t) (Dag.eval η u) := by
  split at h
  · next u' hu => exact .trans (.step (rewriteTop_sound g hu hη)) (nf_sound g hη fuel u' u h)
  · cases h; exact .basis (.refl _)

theorem instNf_sound {th : Theory y} (g : th.Good) {vs : Nat → SortId} {η : Nat → Term (Sig y)}
    (hη : ∀ j, HasSort (η j) (vs j)) (θ : Nat → D y) (bad : Nat → Bool) :
    ∀ n t u, instNf th vs θ bad n t = some u →
      Reduces (ruleRoot th.rules) (Dag.eval η (subst θ t)) (Dag.eval η u) := by
  intro n
  induction n with
  | zero => intro t u h; simp [instNf] at h
  | succ n ih =>
    intro t u h
    rw [instNf.eq_def] at h
    dsimp only at h
    split at h
    · cases h; exact .basis (eval_norm _ _ η _).symm
    · obtain ⟨t', hin, hrest⟩ := Option.bind_eq_some_iff.mp h
      have inner : Reduces (ruleRoot th.rules) (Dag.eval η (subst θ t)) (Dag.eval η t') := by
        cases t with
        | free f args =>
          obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp hin
          rw [subst_free, Dag.eval_free, Dag.eval_free, List.map_map]
          exact reduces_free ((mapM_both has).map (f := Dag.eval η ∘ subst θ) (g := Dag.eval η)
            fun a b e => ih a b e)
        | comm f a b =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hin
          obtain ⟨a', ha, b', hb, rfl⟩ := hin
          refine .trans ?_ (.basis (Dag.eval_mkComm _ _ η f a' b').symm)
          rw [subst, Dag.eval_comm, Dag.eval_comm]
          exact .comm f (ih a a' ha) (ih b b' hb)
        | ac f args =>
          obtain ⟨as, has, rfl⟩ := Option.map_eq_some_iff.mp hin
          refine .trans ?_ (.basis (Dag.eval_normAC _ _ η f as).symm)
          rw [subst_ac, Dag.eval_ac, Dag.eval_ac, List.map_map]
          exact reduces_product f ((mapM_both has).map (f := Dag.eval η ∘ subst θ) (g := Dag.eval η)
            fun a b e => ih a b e)
        | var i => cases hin; rw [subst]; exact .basis (.refl _)
        | atom a => cases hin; rw [subst]; exact .basis (.refl _)
      exact inner.trans (top_sound g hη hrest)

theorem rebuildNf_sound {th : Theory y} (g : th.Good) {vs : Nat → SortId} {η : Nat → Term (Sig y)}
    (hη : ∀ j, HasSort (η j) (vs j)) (θ : Nat → D y) (bad : Nat → Bool) (fuel : Nat) (repl : D y) :
    ∀ path t u, rebuildNf th vs θ bad fuel t path repl = some u →
      Reduces (ruleRoot th.rules) (Dag.eval η (rebuild θ t path repl)) (Dag.eval η u) := by
  intro path
  induction path with
  | nil => intro t u h; rw [rebuildNf] at h; rw [rebuild]; exact nf_sound g hη fuel repl u h
  | cons j rest ih =>
    intro t u h
    unfold rebuildNf at h
    unfold rebuild
    cases t with
    | free f args =>
      dsimp only at h ⊢
      obtain ⟨as, has, hrest⟩ := Option.bind_eq_some_iff.mp h
      refine .trans ?_ (top_sound g hη hrest)
      rw [Dag.eval_free, Dag.eval_free, List.map_map]
      apply reduces_free
      refine (mapM_both has).map (R := fun x b => (if x.2 == j then rebuildNf th vs θ bad fuel x.1 rest repl
        else instNf th vs θ bad fuel x.1) = some b) ?_
      intro x b hb
      simp only [Function.comp]
      split at hb
      · next hx => simp only [hx, ↓reduceIte]; exact ih x.1 b hb
      · next hx => simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact instNf_sound g hη θ bad fuel x.1 b hb
    | comm f a b =>
      by_cases hj : (j == 0) = true
      · simp only [hj, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a', ha, b', hb, hrest⟩ := h
        refine .trans ?_ (.trans (.basis (Dag.eval_mkComm _ _ η f a' b').symm) (top_sound g hη hrest))
        rw [Dag.eval_comm, Dag.eval_comm]
        exact .comm f (ih a a' ha) (instNf_sound g hη θ bad fuel b b' hb)
      · simp only [hj, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a', ha, b', hb, hrest⟩ := h
        refine .trans ?_ (.trans (.basis (Dag.eval_mkComm _ _ η f a' b').symm) (top_sound g hη hrest))
        rw [Dag.eval_comm, Dag.eval_comm]
        exact .comm f (instNf_sound g hη θ bad fuel a a' ha) (ih b b' hb)
    | ac f args =>
      dsimp only at h ⊢
      split at h
      · next e m hj =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨e', he, os, hos, hrest⟩ := h
        refine .trans ?_ (.trans (.basis (Dag.eval_normAC _ _ η f (e' :: os)).symm) (top_sound g hη hrest))
        rw [Dag.eval_ac, Dag.eval_ac]
        apply reduces_product
        rw [List.map_cons, List.map_cons, List.map_map]
        exact .cons (ih e e' he) ((mapM_both hos).map (f := Dag.eval η ∘ subst θ) (g := Dag.eval η)
          fun a b hb => instNf_sound g hη θ bad fuel a b hb)
      · exact nf_sound g hη fuel _ u h
    | var i => dsimp only at h ⊢; exact nf_sound g hη fuel _ u h
    | atom a => dsimp only at h ⊢; exact nf_sound g hη fuel _ u h

end

end TamarinAlgebra.MaudeVariants
