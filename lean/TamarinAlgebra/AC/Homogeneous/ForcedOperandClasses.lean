import TamarinAlgebra.AC.Basis.ACForcedCoordinates
import TamarinAlgebra.AC.Basis.ACForcedEquations
import TamarinAlgebra.AC.Homogeneous.OperandBatch

namespace TamarinAlgebra.ForcedOperandClasses
open ACBasis

private def asRow {n} (pair : OperandBatch.Row n) : ACRowElimination.Row (Fin n) :=
  ⟨pair.1.ids,pair.2.ids⟩

private theorem row_sources {sig : Signature} [DecidableEq sig.ACSym] {n : Nat}
    {f : sig.ACSym} {term : Fin n → Term sig} {batch selected}
    (layout : OperandBatch.Represents f term batch selected) :
    ∀ r ∈ batch.map asRow, ∃ e ∈ selected, ACRowElimination.Represents r f term e := by
  have side (s : OperandBatch.Side n) (t : Term sig) (h : s.Represents f term t) :
      ∃ u, ACRepresentation.decode f (s.ids.map term) = some u ∧ EquivB t u := by
    obtain ⟨v,hv,eq⟩ := ACRepresentation.flatten_correct f t
    exact ⟨_,rfl,((ACRepresentation.decode_perm f h _ _ rfl hv).trans eq).symm⟩
  induction layout with
  | nil => simp
  | @cons l r e rs es left right _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨e,List.mem_cons_self,side l _ left,side r _ right⟩
    · obtain ⟨e,member,rep⟩ := ih row rest
      exact ⟨e,List.mem_cons_of_mem _ member,rep⟩

/-- The occurrence rows of a batch of operand equations. -/
def incidenceRows {n} (batch : List (OperandBatch.Row n)) : List (Row n) :=
  (batch.map asRow).map ACLinearConsequence.incidence

/-- Two operands of a selection whose coordinates receive the same label are
equal under every solution of the problem. -/
theorem forced_of_labels {sig : Signature} [DecidableEq sig.ACSym] (f : sig.ACSym) {n : Nat}
    (term : Fin n → Term sig) (batch : List (OperandBatch.Row n)) (selected p : Problem sig)
    (layout : OperandBatch.Represents f term batch selected) (part : selected ⊆ p)
    (out : Vector Nat n) (returned : ForcedCoordinates.run (incidenceRows batch) = some out)
    (i j : Fin n) (usedI : i ∈ OperandBatch.used batch) (usedJ : j ∈ OperandBatch.used batch)
    (same : out[i] = out[j]) : ACForcedEquations.Forced p [⟨term i,term j⟩] := by
  apply ACForcedEquations.forced_pair_of_holds f term p (batch.map asRow)
    (fun r hr => by
      obtain ⟨e,he,rep⟩ := row_sources layout r hr
      exact ⟨e,part he,rep⟩) i j
  · intro k member
    have used : k ∈ OperandBatch.used batch := by
      rcases List.mem_cons.mp member with rfl|rest
      · exact usedI
      · obtain rfl := List.mem_singleton.mp rest; exact usedJ
    obtain ⟨pair,hp,hk⟩ := List.mem_flatMap.mp used
    exact ⟨asRow pair,List.mem_map_of_mem hp,hk⟩
  · exact ForcedCoordinates.run_correct.sound _ out returned i j same

end TamarinAlgebra.ForcedOperandClasses
