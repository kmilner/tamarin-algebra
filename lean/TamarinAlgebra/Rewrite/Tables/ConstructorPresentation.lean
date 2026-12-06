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

/-- The structural row tests: a projection, a ground result reduced to the
depth `depth` gives each term, or a constructor result that every overlap
agrees with. -/
def checkedRow (rs : Problem s) (depth : Term s → Nat) (r : Equation s) : Bool :=
  projectionRow rs r || groundRow rs depth r || overlapRow rs r

private theorem row_obligations {rs : Problem s} {depth r} (mem : r ∈ rs)
    (scope : ReferenceReduction.Bound rs) (checked : checkedRow rs depth r) :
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

theorem checkedRow_sound {rs : Problem s} {depth r} (mem : r ∈ rs)
    (scope : ReferenceReduction.Bound rs) (apps : ∀ q ∈ rs, Application q.lhs)
    (ok : checkedRow rs depth r) : SubtermVariants.ResultRow rs r ∧ NormalAlgebra.UniqueRow rs r :=
  let h := row_obligations mem scope ok
  ⟨h.1,h.2 apps⟩

/-- The structural row tests that need neither reduction nor unification: a
projection, or a constant result (`constantRow`). They pass `checkedRow` at
every depth. -/
def freeRow (rs : Problem s) (r : Equation s) : Bool :=
  projectionRow rs r || constantRow rs r

theorem checkedRow_of_free {rs : Problem s} {r} (ok : freeRow rs r) (depth : Term s → Nat) :
    checkedRow rs depth r = true := by
  rcases Bool.or_eq_true_iff.mp ok with projection | constant
  · simp [checkedRow, projection]
  · simp [checkedRow, groundRow_of_constantRow constant]

/-- `checkedRow` with the depth `SymbolWeight.depth w`, in the work counter
(`groundRowWork`, `overlapRowWork`). -/
def checkedRowWork (rs : Problem s) (w : Head s → Nat) (r : Equation s) :
    Work {b : Bool // b = checkedRow rs (SymbolWeight.depth w) r} :=
  if projection : projectionRow rs r then pure ⟨true, by simp [checkedRow, projection]⟩
  else do
    let ⟨ground, e⟩ ← groundRowWork rs (SymbolWeight.depth w) r
    if yes : ground then pure ⟨true, by simp [checkedRow, ← e, yes]⟩
    else do
      let ⟨overlap, e'⟩ ← overlapRowWork rs r
      pure ⟨overlap, by simp only [Bool.not_eq_true] at projection yes; simp [checkedRow, projection, ← e, yes, e']⟩

/-- Whether `checkedRowWork` passes each of `rows` within the counter `fuel`. -/
def checkedRows (rs : Problem s) (w : Head s → Nat) (fuel : Nat) (rows : Problem s) : Bool :=
  match (Work.allEq rows (checkedRowWork rs w)).eval fuel with
  | some b => b.val
  | none => false

/-- A standalone constructor-pattern presentation: the weight decreases, sorts
are kept, and every row passes the structural tests within the counter. -/
def accepts (w : Head s → Nat) (fuel : Nat) (rs : Problem s) : Bool :=
  SymbolWeight.decreasing w rs && TableDecrease.sorted rs && checkedRows rs w fuel rs

end TamarinAlgebra.ConstructorRows
