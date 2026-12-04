import TamarinAlgebra.Runtime.AC.Feasibility.ACFeasibility
import TamarinAlgebra.Unify.FactoredUnification
import TamarinAlgebra.AC.Feasibility.ACLowRank
import TamarinAlgebra.AC.Feasibility.ACCertificate
import TamarinAlgebra.AC.Feasibility.ACSmallSeparator
import TamarinAlgebra.AC.Feasibility.ACSingleCorrection
import TamarinAlgebra.AC.Feasibility.ACPairCorrection
import TamarinAlgebra.AC.Feasibility.ACThreeColumns
import TamarinAlgebra.AC.Feasibility.ACColumnQuotient
import TamarinAlgebra.AC.Feasibility.ACColumnSupport
import TamarinAlgebra.AC.Feasibility.ACAdjustmentCoverage
import TamarinAlgebra.AC.Feasibility.ACRowReductionCoverage
import TamarinAlgebra.AC.Feasibility.ACReducedFeasibility
import TamarinAlgebra.AC.Feasibility.ACRationalProjection
import TamarinAlgebra.AC.Homogeneous.HomogeneousContract

namespace TamarinAlgebra.ACFeasibility
open ACBasis Homogeneous

def TailWithin {n} : List (Row n) → Prop
  | [] => True
  | _ :: rs => Within rs

def ConeTailWithin {n} : List (Row n) → Prop
  | [] => True
  | _ :: rs => RationalProjection.Within rs

/-- Any of these input domains requires a definitive answer. An
implementation may decide additional systems using any sound certificate. -/
inductive BaseRequired {n} (rs : List (Row n)) : Prop where
  | direct : DirectWithin rs → BaseRequired rs
  | basis : n ≤ 32 → (TailWithin rs ∨ ConeTailWithin rs) → BaseRequired rs
  | reduced : RowReduction.Within rs → BaseRequired rs
  | triangular : Adjustment.Within rs → BaseRequired rs
  | twoRows : rs.length ≤ 2 → BaseRequired rs
  | lowRank : LowRank.Within rs → BaseRequired rs
  | threeColumns : n = 3 → BaseRequired rs
  | singleCorrection : SingleCorrection.Within rs → BaseRequired rs
  | pairCorrection : PairCorrection.Within rs → BaseRequired rs
  | separator : SmallSeparator.Within rs → BaseRequired rs

/-- Each established domain also applies to the canonical quotient of an
input containing repeated columns, independently of its original width. -/
inductive Required {n} (rs : List (Row n)) : Prop where
  | original : BaseRequired rs → Required rs
  | quotient : ColumnQuotient.Within (@BaseRequired) rs → Required rs

namespace Required
variable {n : Nat} {rs : List (Row n)}

theorem lowRank (h : LowRank.Within rs) : Required rs := .original (.lowRank h)

theorem fewColumns (h : n ≤ 3) : Required rs := by
  by_cases eq : n = 3
  · exact .original (.threeColumns eq)
  · apply lowRank
    intro p _ q _ r _ i j k
    have repeated : i = j ∨ i = k ∨ j = k := by omega
    rcases repeated with rfl | rfl | rfl <;> dsimp <;> grind

end Required

private theorem rowFeasible_iff {n} (r : Row n) (rs : List (Row n)) (gs : List (Vec n))
    (basis : Cone.ScaleCorrect rs gs) : rowFeasible r gs = true ↔ Feasible (r :: rs) := by
  rw [Feasible,Cone.last_row_iff r rs gs basis]
  simp [rowFeasible,List.all_eq_true,List.any_eq_true,PositiveWitness.enabled,
    List.get_eq_getElem]
  have getEq : (fun j : Fin gs.length => gs[j.val]) = gs.get := by
    funext j; simp [List.get_eq_getElem]
  rw [getEq]
  exact forall_congr' fun _ => exists_congr fun _ => and_comm

private theorem rows_correct {n} (rs : List (Row n)) :
    (∀ b, feasibleRows rs = some b → (b = true ↔ Feasible rs)) ∧
    ((TailWithin rs ∨ ConeTailWithin rs) → (feasibleRows rs).isSome) := by
  cases rs with
  | nil =>
    have feasible : Feasible (n := n) [] := ⟨fun _ => 1,by simp [SystemHolds],by simp⟩
    simp [feasibleRows,feasible]
  | cons r rs =>
    constructor
    · intro b run
      obtain ⟨gs,hg,eq⟩ := Option.bind_eq_some_iff.mp run
      obtain rfl := Option.some.inj eq
      apply rowFeasible_iff
      cases cone : RationalProjection.basis rs with
      | some rays =>
        change (RationalProjection.basis rs <|> boundedBasis rs) = some gs at hg
        simp [cone] at hg
        exact hg ▸ RationalProjection.basis_correct rs rays cone
      | none =>
        change (RationalProjection.basis rs <|> boundedBasis rs) = some gs at hg
        simp [cone] at hg
        rw [(bounded_spec _).1 gs hg]
        exact Cone.of_exact _ _ (generate_correct _)
    · intro domain
      cases cone : RationalProjection.basis rs with
      | some gs => simp [feasibleRows,cone]
      | none =>
        rcases domain with old|new
        · simp [feasibleRows,cone,(bounded_spec rs).2 old]
        · obtain ⟨_,yes,_⟩ := RationalProjection.basis_within rs new
          simp [cone] at yes

private def Decides (o : Option Bool) (p : Prop) := ∀ b, o = some b → (b = true ↔ p)

private theorem fallback {a b : Option Bool} {p : Prop} (ha : Decides a p) (hb : Decides b p) :
    Decides (a <|> b) p := by
  cases h : a with
  | none => simpa using hb
  | some value => simpa [h] using ha

private theorem initial_sound {n} (rs : List (Row n)) : Decides (initialRows rs) (Feasible rs) := by
  unfold initialRows
  split
  · rename_i p q
    intro b h
    cases Option.some.inj h
    exact TwoRow.decidePair_iff p q
  · exact fallback (direct_sound _) (fun _ => LowRank.run_sound)

private theorem fast_sound {n} (rs : List (Row n)) : Decides (fastRows rs) (Feasible rs) := by
  apply fallback (initial_sound rs)
  apply fallback _ (reducedFeasible_sound rs)
  by_cases small : n ≤ 32
  · simp only [small,↓reduceIte]
    exact (rows_correct rs).1
  · simp [small,Decides]

private theorem main_sound {n} (rs : List (Row n)) : Decides (mainRows rs) (Feasible rs) :=
  fallback (fast_sound rs) (fallback (ThreeColumns.run_sound rs)
    (fallback (SingleCorrection.run_sound rs) (fun _ h => certifiedSearch_sound rs h)))

private theorem remaining_sound {n} (rs : List (Row n)) : Decides (remainingRows rs) (Feasible rs) :=
  fallback (SmallSeparator.run_sound rs)
    (fallback (PairCorrection.run_sound rs) (fun _ h => ColumnSupport.run_correct rs 4096 h))

private theorem base_sound {n} (rs : List (Row n)) : Decides (baseRows rs) (Feasible rs) :=
  fallback (main_sound rs) (remaining_sound rs)

theorem checkedRows {n} (rs : List (Row n)) : ∀ b, checkRows rs = some b → (b = true ↔ Feasible rs) :=
  fallback (main_sound rs) (fallback (fun _ h => ColumnQuotient.run_sound (@baseRows) base_sound rs h)
    (remaining_sound rs))

theorem term_feasible_iff {sig : Signature} (f : sig.ACSym) (rows : List ACSystem.Row) {n}
    (fr : ACSystem.Frame f rows n) :
    (ACSystem.problem f rows).Satisfiable ↔ Feasible (rows.map (encode fr.names)) := by
  have live v : v ∈ ACSystem.variables rows ↔ ∃ i, fr.names i = v :=
    ⟨fr.live v,fun ⟨i,e⟩ => e ▸ fr.used i⟩
  have sorts v (hv : v ∈ ACSystem.variables rows) : Subsort (sig.acSort f) v.sort := by
    obtain ⟨i,rfl⟩ := fr.live v hv
    rw [fr.sorts]; exact .refl _
  have basis := generate_correct (rows.map (encode fr.names))
  exact (satisfiable_iff_basis_support f fr.names fr.injective rows live sorts _ basis).trans
    (coversCoordinates_iff _ _ basis)

end TamarinAlgebra.ACFeasibility
