import TamarinAlgebra.Match.Matching

namespace TamarinAlgebra.Matching
variable {sig : Signature}

noncomputable def merge (p : Problem sig) (σ τ : Substitution sig) : Substitution sig := by
  classical
  exact {
  image := fun v => if Observed p v then σ.image v else τ.image v
  support := σ.support ++ τ.support
  outside := by
    intro v hv
    have hs : v ∉ σ.support := fun h => hv (List.mem_append_left _ h)
    have ht : v ∉ τ.support := fun h => hv (List.mem_append_right _ h)
    split <;> simp_all [σ.outside v hs, τ.outside v ht]
  sorted := by
    intro v
    split
    · exact σ.sorted v
    · exact τ.sorted v
  }

/-- When all pattern variables are bindable, existence of a match is independent
of the scope condition: bindings outside the pattern can always be dropped. -/
theorem Complete.exists_match_iff {p : Problem sig} {answers : List (Substitution sig)}
    (h : Complete p (fun _ => True) answers) :
    (∃ σ, Matches p σ) ↔ answers ≠ [] := by
  classical
  constructor
  · rintro ⟨σ,hm⟩ rfl
    let restricted := merge p σ Substitution.identity
    apply (empty_iff p _).mp h
    refine ⟨restricted,matches_of_agrees hm ?_,?_⟩
    · intro v hv
      simp [restricted,merge,hv,EquivB.refl]
    · intro v hv
      have absent : ¬ Observed p v := fun obs => hv ⟨obs,trivial⟩
      simp [restricted,merge,absent,Substitution.identity]
  · intro ne
    obtain ⟨σ,mem⟩ := List.exists_mem_of_ne_nil answers ne
    exact ⟨σ,(h.sound σ mem).1⟩

end TamarinAlgebra.Matching

namespace TamarinAlgebra.Matching
variable {sig : Signature} {p : Problem sig} {bindable : Variable → Prop}
  {xs ys : List (Substitution sig)}

theorem Complete.nonempty_iff (h : Complete p bindable xs) :
    xs ≠ [] ↔ ∃ σ, Matches p σ ∧ Scoped p bindable σ := by
  cases xs with
  | nil => simpa using (empty_iff p bindable).mp h
  | cons σ rest => exact ⟨fun _ => ⟨σ,h.sound σ List.mem_cons_self⟩, by simp⟩

end TamarinAlgebra.Matching
