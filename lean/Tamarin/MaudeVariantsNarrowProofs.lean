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

end Tamarin.MaudeVariants
