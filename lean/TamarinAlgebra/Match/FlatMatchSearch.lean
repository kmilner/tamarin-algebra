import TamarinAlgebra.Runtime.Match.FlatMatch

namespace TamarinAlgebra.FlatMatchSearch
variable {α : Type}

theorem mem_sublists (xs ys : List α) : xs ∈ sublists ys ↔ List.Sublist xs ys := by
  induction ys generalizing xs with
  | nil => simp [sublists]
  | cons y ys ih =>
    constructor
    · intro h
      simp only [sublists, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨zs, hz, rfl⟩
      · exact (ih _).mp h |>.cons y
      · exact (ih _).mp hz |>.cons_cons y
    · intro h
      cases h with
      | cons _ h => exact List.mem_append_left _ ((ih _).mpr h)
      | cons_cons _ h => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, (ih _).mpr h, rfl⟩)

theorem sublists_map {β : Type} (f : α → β) (xs : List α) :
    sublists (xs.map f) = (sublists xs).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sublists, ih, List.map_append, List.map_map, Function.comp_def]

end TamarinAlgebra.FlatMatchSearch
