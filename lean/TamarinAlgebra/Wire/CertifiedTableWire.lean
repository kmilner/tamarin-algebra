import TamarinAlgebra.Rewrite.Tables.CertifiedTable
import TamarinAlgebra.Wire.TableWire
import TamarinAlgebra.Spec.Wire.Tables
import TamarinAlgebra.Wire.KernelDecode

/-! One certificate can justify both staged operations on the same complete
rule table. Its result is independent of which observations are selected. -/
namespace TamarinAlgebra.CertifiedTableWire

/-- The certifier's verdict on the packet (`CertifiedTable.verdict`), `rejected`
when it does not decode (`run_eq`). It reads the packet with
`TableWire.inputR`, which the kernel evaluates faster; the compiled code reads
it with `TableWire.input`. -/
def run (ds : Array UInt64) (ns : Array (Array UInt64)) (rules : Array UInt64) (fuel : UInt64) : CertifyVerdict :=
  match TableWire.inputR ds ns rules #[] with
  | none => .rejected
  | some ⟨_,rs,_⟩ => CertifiedTable.verdict rs fuel.toNat

theorem run_eq (ds : Array UInt64) (ns : Array (Array UInt64)) (rules : Array UInt64) (fuel : UInt64) :
    run ds ns rules fuel = match TableWire.input ds ns rules #[] with
      | none => .rejected
      | some ⟨_,rs,_⟩ => CertifiedTable.verdict rs fuel.toNat := by
  rw [run, TableWire.inputR_eq]

/-- A replacement can certify additional theories by proving their semantic
properties. Recognizing the existing class is a minimum coverage obligation. -/
def Correct (check : Array UInt64 → Array (Array UInt64) → Array UInt64 → UInt64 → CertifyVerdict) : Prop :=
  ∀ ds ns es fuel, match TableWire.input ds ns es #[] with
    | none => check ds ns es fuel = .rejected
    | some ⟨_,rs,_⟩ =>
      (CertifiedTable.admits rs fuel.toNat → check ds ns es fuel = .accepted) ∧
      (check ds ns es fuel = .accepted → Certified rs)

theorem correct : Correct run := by
  intro ds ns es fuel
  cases h : TableWire.input ds ns es #[] with
  | none => simp [run_eq,h]
  | some packet =>
    obtain ⟨d,rs,q⟩ := packet
    simp only [run_eq,h,CertifiedTable.verdict_accepted]
    exact ⟨id,CertifiedTable.admits_sound (fuel := fuel.toNat)⟩

/-- A kernel proof on a concrete baseline packet applies to every executable
checker satisfying the replacement contract. -/
theorem Correct.admits {check} (spec : Correct check) {ds ns es fuel}
    (baseline : run ds ns es fuel = .accepted) : check ds ns es fuel = .accepted := by
  have h := spec ds ns es fuel
  rw [run_eq] at baseline
  split at h
  · simp_all
  · rename_i decoded
    rw [decoded] at baseline
    exact h.1 ((CertifiedTable.verdict_accepted _ _).mp baseline)

theorem sound {check} (spec : Correct check) {ds ns es roots d rs q fuel}
    (decoded : TableWire.input ds ns es roots = some ⟨d,rs,q⟩) (hit : check ds ns es fuel = .accepted) :
    Certified rs := by
  have contract := spec ds ns es fuel
  rw [TableWire.withoutObservations decoded] at contract
  exact contract.2 hit

/-- A decoded table of constructor-pattern rules whose results are subterms
or constants is certified, at every depth. -/
theorem subterm {ds ns es d rs q} (decoded : TableWire.input ds ns es #[] = some ⟨d,rs,q⟩)
    (cls : SubtermTable.Presentation rs) (fuel : UInt64) : run ds ns es fuel = .accepted := by
  simp only [run_eq,decoded]
  exact (CertifiedTable.verdict_accepted _ _).mpr (CertifiedTable.admits_subterm cls fuel.toNat)

/-- Acceptance is monotone in the budget. -/
theorem mono {ds ns es} {fuel fuel' : UInt64} (hit : run ds ns es fuel = .accepted) (le : fuel ≤ fuel') :
    run ds ns es fuel' = .accepted := by
  rw [run_eq] at hit ⊢
  split at hit
  · cases hit
  · exact (CertifiedTable.verdict_accepted _ _).mpr
      (CertifiedTable.admits_mono ((CertifiedTable.verdict_accepted _ _).mp hit) (UInt64.le_iff_toNat_le.mp le))

/-- A rejection holds at every larger budget. -/
theorem rejected_mono {ds ns es} {fuel fuel' : UInt64} (h : run ds ns es fuel = .rejected) (le : fuel ≤ fuel') :
    run ds ns es fuel' = .rejected := by
  rw [run_eq] at h ⊢
  split at h
  · rfl
  · exact CertifiedTable.verdict_rejected_mono h (UInt64.le_iff_toNat_le.mp le)

/-- A packet rejected at a budget is accepted at no budget. -/
theorem rejected {ds ns es} {fuel : UInt64} (h : run ds ns es fuel = .rejected) (fuel' : UInt64) :
    run ds ns es fuel' ≠ .accepted := by
  rw [run_eq] at h ⊢
  split at h
  · exact nofun
  · exact CertifiedTable.verdict_rejected h _

end TamarinAlgebra.CertifiedTableWire
