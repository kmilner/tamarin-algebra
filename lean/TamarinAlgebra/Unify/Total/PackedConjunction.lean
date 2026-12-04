import TamarinAlgebra.Match.Matching
import TamarinAlgebra.Spec.Wire.Packets

/-! Maude's administrative list, cons and nil are free at TOP. Tamarin's
variables range over the algebraic sorts below TOP, so a substitution acts
only on the algebraic leaves of these spines. The same decomposition serves
unification and matching, with different relations on the leaves. -/
namespace TamarinAlgebra.PackedConjunction

variable {α β : Type} {s : Signature}

def pair : Spine α → Spine β → Option (List (α × β))
  | .leaf a, .leaf b => some [(a,b)]
  | .nil, .nil => some []
  | .cons a as, .cons b bs => return (← pair a b) ++ (← pair as bs)
  | _, _ => none

theorem pair_correct (a : Spine α) (b : Spine β) :
    match pair a b with
    | none => ∀ r : α → β → Prop, ¬ a.Related r b
    | some qs => qs.map Prod.fst = a.leaves ∧ qs.map Prod.snd = b.leaves ∧
        ∀ r : α → β → Prop, a.Related r b ↔ ∀ q ∈ qs, r q.1 q.2 := by
  induction a generalizing b with
  | leaf x => cases b <;> simp [pair,Spine.Related,Spine.leaves]
  | nil => cases b <;> simp [pair,Spine.Related,Spine.leaves]
  | cons a as ia ias =>
    cases b with
    | leaf x => simp [pair,Spine.Related]
    | nil => simp [pair,Spine.Related]
    | cons b bs =>
      specialize ia b
      specialize ias bs
      cases h : pair a b with
      | none => simp [h] at ia; simp [pair,h,Spine.Related,ia]
      | some qs =>
        simp only [h] at ia
        cases hs : pair as bs with
        | none => simp [hs] at ias; simp [pair,h,hs,Spine.Related,ias]
        | some rest =>
          simp only [hs] at ias
          simp [pair,h,hs,Spine.Related,Spine.leaves,ia.1,ia.2.1,ias.1,ias.2.1,ia.2.2,ias.2.2]
          grind

def run (nodes : Rows) (limit lhs rhs : UInt64) : Rows :=
  match input nodes limit lhs rhs with
  | none => #[#[0]]
  | some (a,b) => match pair a b with
    | none => #[#[2]]
    | some qs => emit qs

theorem correct : Correct run := by
  intro ns n l r
  cases hi : input ns n l r with
  | none => simp [run,hi]
  | some roots =>
    obtain ⟨a,b⟩ := roots
    have h := pair_correct a b
    cases hp : pair a b with
    | none => exact .inl ⟨by simp [run,hi,hp],by simpa [hp] using h⟩
    | some qs => exact .inr ⟨qs,by simp [run,hi,hp],by simpa [hp] using h⟩

end TamarinAlgebra.PackedConjunction
