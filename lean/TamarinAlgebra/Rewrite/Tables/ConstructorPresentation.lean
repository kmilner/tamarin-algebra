import TamarinAlgebra.Rewrite.NormalAlgebra
import TamarinAlgebra.Unify.Mixed.MixedGroundRows
import TamarinAlgebra.Rewrite.Tables.ConstructorRowOverlaps
import TamarinAlgebra.Rewrite.SymbolWeight

/-! A finite checker for standalone constructor-pattern presentations.
The local row test also applies to other heads of a mixed theory. -/
namespace TamarinAlgebra.ConstructorRows
open Rewriting ConstructorVariants
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym]
  [DecidableEq s.ACSym] [DecidableEq s.Atom]

def checkedRow (rs : Problem s) (fuel : Nat) (r : Equation s) : Bool :=
  projectionRow rs r || groundRow rs fuel r || overlapRow rs r

private theorem row_obligations {rs : Problem s} {fuel r} (mem : r ∈ rs)
    (scope : ReferenceReduction.Bound rs) (checked : checkedRow rs fuel r) :
    SubtermVariants.ResultRow rs r ∧ ((∀ q ∈ rs, Application q.lhs) → NormalAlgebra.UniqueRow rs r) := by
  simp only [checkedRow,Bool.or_eq_true] at checked
  rcases checked with (hp | hg) | ho
  · have ok := (projectionRow_iff rs r mem).mp hp
    exact ⟨.inl (ok.subterm mem),fun apps σ norm _ _ l k =>
      (ok.result mem apps σ norm l).trans (ok.result mem apps σ norm k).symm⟩
  · have ok := groundRow_sound scope hg
    exact ⟨.inl (ok.subterm mem),fun apps σ norm _ _ => ok.unique mem apps σ norm⟩
  · obtain ⟨pat,inert⟩ := overlapRow_shape ho
    refine ⟨.inr ⟨?_,inert⟩,fun apps σ norm _ _ l k =>
      (overlapRow_result ho mem apps σ norm l).trans (overlapRow_result ho mem apps σ norm k).symm⟩
    cases h : r.lhs <;> simp_all [Pattern]

theorem checkedRow_sound {rs : Problem s} {fuel r} (mem : r ∈ rs)
    (scope : ReferenceReduction.Bound rs) (apps : ∀ q ∈ rs, Application q.lhs)
    (ok : checkedRow rs fuel r) : SubtermVariants.ResultRow rs r ∧ NormalAlgebra.UniqueRow rs r :=
  let h := row_obligations mem scope ok
  ⟨h.1,h.2 apps⟩

def accepts (w : Head s → Nat) (fuel : Nat) (rs : Problem s) : Bool :=
  SymbolWeight.decreasing w rs && TableDecrease.sorted rs && rs.all (checkedRow rs fuel)

end TamarinAlgebra.ConstructorRows
