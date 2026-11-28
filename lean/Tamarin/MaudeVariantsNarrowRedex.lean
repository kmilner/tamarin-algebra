import Tamarin.MaudeVariantsNarrowPositions
import Tamarin.ContextualReduction
import Tamarin.DHProduct
import Tamarin.MaudeUnifyFinishProofs

/-!
# Where a reducible instance of a variant's term is reducible

A rewrite at the subterm at a position of a term is a rewrite of the term
(`rebuild_step`), and a reducible instance of a well-formed term whose
variables have normal values, under a coherent theory, has an instance of the
left side of an equation at a position whose top symbol indexes it
(`redex_at`).
-/
namespace Tamarin.MaudeVariants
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

end Tamarin.MaudeVariants
