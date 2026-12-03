import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsShape
import TamarinAlgebra.Maude.Variants.MaudeVariantsDescent

/-!
# The theory of `answer` meets the premises of the search proofs

The checks `answer` makes of its theory (`sortedB`, `goodEqns`, `coherent` and
the guard on fact wrappers) give `Theory.Good`, `CoherentTh`, that every
equation is indexed under the top symbol of its left side, and that no left
side has a fact wrapper at the top.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting

variable {y : Syms}

/-- One step of the index that `Theory.make` builds. -/
private def addTop (m : Std.HashMap (Nat × Nat) (Array (Eqn y))) (e : Eqn y) :
    Std.HashMap (Nat × Nat) (Array (Eqn y)) :=
  match e.top with
  | some k => m.insert k ((m.getD k #[]).push e)
  | none => m

private theorem make_byTop (rt : RankTable) (es : Array (Eqn y)) :
    (Theory.make rt es).byTop = es.toList.foldl addTop {} := by
  show Array.foldl addTop {} es = _
  rw [Array.foldl_toList]

private theorem addTop_sound (Q : Eqn y → Prop) :
    ∀ (l : List (Eqn y)) (m : Std.HashMap (Nat × Nat) (Array (Eqn y))),
      (∀ k, ∀ e ∈ m.getD k #[], Q e) → (∀ e ∈ l, Q e) → ∀ k, ∀ e ∈ (l.foldl addTop m).getD k #[], Q e
  | [], _, hm, _ => hm
  | a :: l, m, hm, hl => by
    refine addTop_sound Q l _ ?_ (fun e he => hl e (List.mem_cons_of_mem _ he))
    intro k e he
    unfold addTop at he
    split at he
    · rw [Std.HashMap.getD_insert] at he
      split at he
      · rcases Array.mem_push.mp he with he | he
        · exact hm _ e he
        · exact he ▸ hl a List.mem_cons_self
      · exact hm k e he
    · exact hm k e he

private theorem addTop_mono :
    ∀ (l : List (Eqn y)) (m : Std.HashMap (Nat × Nat) (Array (Eqn y))) k e,
      e ∈ m.getD k #[] → e ∈ (l.foldl addTop m).getD k #[]
  | [], _, _, _, h => h
  | a :: l, m, k, e, h => by
    refine addTop_mono l _ k e ?_
    unfold addTop
    split
    · rw [Std.HashMap.getD_insert]
      split
      · next k' _ heq =>
        have : k' = k := by simpa using heq
        subst this
        exact Array.mem_push.mpr (.inl h)
      · exact h
    · exact h

private theorem addTop_complete :
    ∀ (l : List (Eqn y)) (m : Std.HashMap (Nat × Nat) (Array (Eqn y))), ∀ e ∈ l, ∀ k, e.top = some k →
      e ∈ (l.foldl addTop m).getD k #[]
  | [], _, _, he, _, _ => nomatch he
  | a :: l, m, e, he, k, hk => by
    rcases List.mem_cons.mp he with rfl | he
    · refine addTop_mono l _ k e ?_
      unfold addTop
      split
      · next k' hk' =>
        rw [hk] at hk'
        cases hk'
        rw [Std.HashMap.getD_insert_self]
        exact Array.mem_push_self
      · next hk' => rw [hk] at hk'; cases hk'
    · exact addTop_complete l _ e he k hk

/-- Every equation `Theory.make` indexes is one of its equations. -/
theorem make_at_mem (rt : RankTable) (es : Array (Eqn y)) :
    ∀ k, ∀ e ∈ (Theory.make rt es).at k, e ∈ es := by
  intro k e he
  cases k with
  | none => simp [Theory.at] at he
  | some k =>
    simp only [Theory.at, make_byTop] at he
    exact addTop_sound (· ∈ es) es.toList {} (by simp) (fun e he => Array.mem_toList_iff.mp he) k e he

/-- `Theory.make` indexes each equation under its key. -/
theorem make_indexed (rt : RankTable) (es : Array (Eqn y)) :
    ∀ e ∈ es, ∀ k, e.top = some k → e ∈ (Theory.make rt es).at (some k) := by
  intro e he k hk
  simp only [Theory.at, make_byTop]
  exact addTop_complete es.toList {} e (Array.mem_toList_iff.mpr he) k hk

/-- `sortedB` decides `Syms.Sorted`. -/
theorem sortedB_sound (h : sortedB y = true) : y.Sorted := by
  intro f T hT i hi
  unfold sortedB at h
  rw [Array.all_eq_true'] at h
  have hp : y.free.getD f (#[], .msg) ∈ y.free ∨ y.free.getD f (#[], .msg) = (#[], .msg) := by
    by_cases hf : f < y.free.size
    · exact .inl (by simp [Array.getD_eq_getD_getElem?, hf])
    · exact .inr (by simp [Array.getD_eq_getD_getElem?, hf])
  generalize y.free.getD f (#[], .msg) = p at hT hi hp ⊢
  obtain ⟨ins, out⟩ := p
  simp only at hT hi ⊢
  rcases hp with hmem | hp
  · have hc := h _ hmem
    subst hT
    have hc : (ins.all fun m => m != .top && m != .kind) = true := by cases T <;> exact hc
    rw [Array.all_eq_true'] at hc
    have hx := hc _ (Array.getElem_mem hi)
    revert hx
    cases ins[i] with
    | pub => exact fun _ => ⟨.pub, rfl⟩
    | fresh => exact fun _ => ⟨.fresh, rfl⟩
    | msg => exact fun _ => ⟨.msg, rfl⟩
    | node => exact fun _ => ⟨.node, rfl⟩
    | nat => exact fun _ => ⟨.nat, rfl⟩
    | top => intro hx; simp at hx
    | kind => intro hx; simp at hx
  · cases hp
    simp at hi

/-- A theory made by `Theory.make` and checked is good once `sortedB` and
`goodEqns` hold. -/
theorem make_good {rt : RankTable} {es : Array (Eqn y)} (hs : sortedB y = true)
    (hg : goodEqns ({ Theory.make rt es with checked := true } : Theory y) = true) :
    ({ Theory.make rt es with checked := true } : Theory y).Good where
  checked := rfl
  eqs e he := by
    unfold goodEqns at hg
    rw [Array.all_eq_true'] at hg
    have h := hg e he
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hl, hr⟩, hb⟩, _⟩ := h
    refine ⟨wfD_sound _ hl, wfD_sound _ hr, fun j hj => ?_⟩
    rw [Dag.allVars_eq, List.all_eq_true] at hb
    simpa using hb j hj
  at_mem := make_at_mem rt es
  sorted := sortedB_sound hs

/-- Every equation of a theory made by `Theory.make`, its keys those of the
left sides, is indexed under the top symbol of its left side once `goodEqns`
holds. -/
theorem make_indexed_top {rt : RankTable} {es : Array (Eqn y)} (htop : ∀ e ∈ es, e.top = topKey e.lhs)
    (hg : goodEqns ({ Theory.make rt es with checked := true } : Theory y) = true) :
    ∀ e ∈ ({ Theory.make rt es with checked := true } : Theory y).eqs, ∃ k, topKey e.lhs = some k ∧
      e ∈ ({ Theory.make rt es with checked := true } : Theory y).at (some k) := by
  intro e he
  unfold goodEqns at hg
  rw [Array.all_eq_true'] at hg
  have h := hg e he
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hk⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  exact ⟨k, hk, make_indexed rt es e he k ((htop e he).trans hk)⟩

/-! ### The theory of `answer` -/

/-- The key of each equation of `answer` is the top of its left side. -/
theorem eqnsOf_top {sig : Theory.Signature} {w : Array (Array UInt64)}
    {eqs : List (D (layout sig).syms × D (layout sig).syms)} :
    ∀ e ∈ eqnsOf sig w eqs, e.top = topKey e.lhs := by
  intro e he
  unfold eqnsOf at he
  obtain ⟨⟨⟨l, r⟩, i⟩, _, rfl⟩ := Array.mem_map.mp he
  simp only
  split <;> rfl

/-- The theory of `answer` is good once `sortedB` and `goodEqns` hold. -/
theorem theory_good {sig : Theory.Signature} {w : Array (Array UInt64)}
    {eqs : List (D (layout sig).syms × D (layout sig).syms)} (hs : sortedB (layout sig).syms = true)
    (hg : goodEqns (theoryOf sig w eqs) = true) : (theoryOf sig w eqs).Good :=
  make_good hs hg

/-- Every equation of the theory of `answer` is indexed under the top symbol of
its left side once `goodEqns` holds. -/
theorem theory_indexed {sig : Theory.Signature} {w : Array (Array UInt64)}
    {eqs : List (D (layout sig).syms × D (layout sig).syms)} (hg : goodEqns (theoryOf sig w eqs) = true) :
    ∀ e ∈ (theoryOf sig w eqs).eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ (theoryOf sig w eqs).at (some k) :=
  make_indexed_top eqnsOf_top hg

section
variable [Interrupt]

/-- `coherent` decides `CoherentTh` once the symbols are sorted. -/
theorem coherent_sound {th : Theory y} (hs : sortedB y = true) (hc : coherent th = true) :
    CoherentTh th := by
  intro e he f ps hl
  unfold coherent at hc
  rw [Array.all_eq_true'] at hc
  have h := hc e he
  rw [hl] at h
  simp only [Array.any_eq_true'] at h
  obtain ⟨e', he', h⟩ := h
  exact ⟨e', he', Tuple.subsumesChecked_sound (sortedB_sound hs) h⟩

/-- The theory of `answer` is coherent once `sortedB` and `coherent` hold. -/
theorem theory_coherent {sig : Theory.Signature} {w : Array (Array UInt64)}
    {eqs : List (D (layout sig).syms × D (layout sig).syms)} (hs : sortedB (layout sig).syms = true)
    (hc : coherent (theoryOf sig w eqs) = true) : CoherentTh (theoryOf sig w eqs) :=
  coherent_sound hs hc

end

/-- No left side of the theory of `answer` has a fact wrapper at the top once
the guard of `answer` holds. -/
theorem theory_inert {sig : Theory.Signature} {w : Array (Array UInt64)}
    {eqs : List (D (layout sig).syms × D (layout sig).syms)}
    (h : (theoryOf sig w eqs).eqs.all (fun e => match topKey e.lhs with
      | some (0, f) => f < (layout sig).wrap
      | _ => true) = true) :
    ∀ e ∈ (theoryOf sig w eqs).eqs, ∀ f, topKey e.lhs = some (0, f) → f < (layout sig).wrap := by
  intro e he f hf
  rw [Array.all_eq_true'] at h
  have h := h e he
  rw [hf] at h
  simpa using h

end TamarinAlgebra.TheoryMaudeVariants
