import Tamarin.MaudeVariantsNarrowUnify

/-!
# The filter of a narrowing step

The cache of canonical answers stays sound and complete (`CacheOk`); the
filter keeps, for every unifier offered to it, one whose bindings of the
term's variables have those of the offered one as an instance; every unifier
in the filter comes from a position, an equation and a sound answer.
-/
namespace Tamarin.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-- The invariant of the cache of a search: a sound memo, and the answers of
every canonical problem complete, the kept ones sound. -/
def CacheOk (th : Theory y) (c : UCache y) : Prop :=
  MemoOk th c.reducibles ∧ ∀ (key : CKey y) (answers : Array (CAnswer y)), c.answers[key]? = some answers →
    ∀ e ∈ th.eqs, e.idx = key.eq → key.node.Wf → (∀ j ∈ key.node.vars, j < key.sorts.size) →
      CSpec th e key.node key.sorts answers

theorem cacheOk_empty (th : Theory y) : CacheOk th {} :=
  ⟨memoOk_empty th, fun key answers h => by simp at h⟩

/-- A unifier of a later filter covers `u`. -/
def Covered (th : Theory y) (filter : Array (Unifier y)) (u : Unifier y) : Prop :=
  ∃ w ∈ filter.toList, w.tup.Inst u.tup

theorem subsumes_sound {th : Theory y} (g : th.Good) {a b : Unifier y} (h : a.subsumes th b = true) :
    a.tup.Inst b.tup := by
  unfold Unifier.subsumes at h
  simp only [g.checked, ↓reduceIte] at h
  exact Tuple.subsumesChecked_sound g.sorted h

theorem offer_mem {th : Theory y} {F : Array (Unifier y)} {u w : Unifier y} (h : w ∈ (offer th F u).toList) :
    w ∈ F.toList ∨ w = u := by
  unfold offer at h
  split at h
  · exact .inl h
  · split at h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton, Array.toList_filter, List.mem_filter] at h
      rcases h with h | h
      · exact .inl h.1
      · exact .inr h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      exact h

theorem offer_self {th : Theory y} (g : th.Good) (F : Array (Unifier y)) (u : Unifier y) :
    Covered th (offer th F u) u := by
  unfold offer
  split
  · next h =>
    obtain ⟨i, hi, hs⟩ := Array.any_eq_true.mp h
    exact ⟨F[i], Array.getElem_mem_toList hi, subsumes_sound g hs⟩
  · split
    · exact ⟨u, by simp, Tuple.Inst.refl _⟩
    · exact ⟨u, by simp, Tuple.Inst.refl _⟩

theorem offer_keep {th : Theory y} (g : th.Good) {F : Array (Unifier y)} (u : Unifier y) {v : Unifier y}
    (h : Covered th F v) : Covered th (offer th F u) v := by
  obtain ⟨w, hw, inst⟩ := h
  unfold offer
  split
  · exact ⟨w, hw, inst⟩
  · split
    · by_cases ev : u.subsumes th w = true
      · exact ⟨u, by simp, (subsumes_sound g ev).trans inst⟩
      · refine ⟨w, ?_, inst⟩
        simp only [Array.toList_push, List.mem_append, Array.toList_filter, List.mem_filter]
        exact .inl ⟨hw, by simpa using ev⟩
    · exact ⟨w, by simp [hw], inst⟩

/-- The unifier that an answer of the canonical problem of `e` at `site` gives. -/
def Site.unifier (site : Site y) (e : Eqn y) (a : CAnswer y) : Unifier y :=
  { ans := a, cs := site.cs, ne := e.sorts.size, path := site.path, rhs := e.rhs, tup := Tuple.embed site.em a.tup }

theorem fold_offer {th : Theory y} (g : th.Good) (site : Site y) (e : Eqn y) :
    ∀ (answers : List (CAnswer y)) (F : Array (Unifier y)),
      let F' := answers.foldl (fun filter a => Interrupt.guard filter fun _ =>
        if a.dropped then filter else offer th filter (site.unifier e a)) F
      (∀ w ∈ F'.toList, w ∈ F.toList ∨ ∃ a ∈ answers, a.dropped = false ∧ w = site.unifier e a) ∧
      (∀ v, Covered th F v → Covered th F' v) ∧
      (∀ a ∈ answers, a.dropped = false → Covered th F' (site.unifier e a))
  | [], F => ⟨fun w h => .inl h, fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | a :: as, F => by
    obtain ⟨m1, c1, s1⟩ := fold_offer g site e as (if a.dropped then F else offer th F (site.unifier e a))
    simp only [List.foldl_cons, Interrupt.guard] at m1 c1 s1 ⊢
    refine ⟨fun w hw => ?_, fun v hv => c1 v ?_, fun b hb hd => ?_⟩
    · rcases m1 w hw with h | ⟨b, hb, hd, rfl⟩
      · split at h
        · exact .inl h
        · rcases offer_mem h with h | rfl
          · exact .inl h
          · next hd => exact .inr ⟨a, List.mem_cons_self, by simpa using hd, rfl⟩
      · exact .inr ⟨b, List.mem_cons_of_mem _ hb, hd, rfl⟩
    · split
      · exact hv
      · exact offer_keep g _ hv
    · rcases List.mem_cons.mp hb with rfl | hb
      · apply c1
        rw [hd]
        exact offer_self g F _
      · exact s1 b hb hd

end Tamarin.MaudeVariants
