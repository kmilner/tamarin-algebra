import TamarinAlgebra.Api

/-! What `Api.certifyReport` says about `Api.certify`. These theorems are not
statements of the contract (`TamarinAlgebra/Contract.lean`, pinned by the
audit): pinning them would pin the explanation and, through it, the checks of
the certifier, which are implementation code that may change in place. CI replays this
module in the kernel from an empty environment (`leanchecker --fresh`), as it
does the contract. -/
namespace TamarinAlgebra.Api

private theorem certify_unfold (T : Theory) (budget : Nat) :
    certify T budget = (T.wellFormed && T.encodable &&
      let p := TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules
      match TableWire.input p.ds p.ns p.es #[] with
      | none => false
      | some ⟨_, rs, _⟩ => CertifiedTable.admits rs (clamp budget).toNat) := rfl

private theorem clamp_toNat (n : Nat) : (clamp n).toNat = min n (UInt64.size - 1) := by
  have size : UInt64.size = 18446744073709551616 := rfl
  unfold clamp
  split
  · rename_i lt
    simp [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    omega
  · simp [size]
    omega

private theorem clamp_le {b b' : Nat} (le : b ≤ b') : (clamp b).toNat ≤ (clamp b').toNat := by
  rw [clamp_toNat, clamp_toNat]
  omega

/-- `certify` is monotone in the budget: a theory accepted at a budget is
accepted at every larger one. -/
theorem certify_mono {T : Theory} {budget budget' : Nat} (h : certify T budget = true) (le : budget ≤ budget') :
    certify T budget' = true := by
  rw [certify_unfold] at h ⊢
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, Bool.true_and] at h ⊢
  generalize TableWire.input _ _ _ #[] = decoded at h ⊢
  rcases decoded with _ | ⟨_, rs, _⟩
  · cases h
  · exact CertifiedTable.admits_mono h (clamp_le le)

/-- The report is `.accepted` exactly when `certify` accepts. -/
theorem certifyReport_accepted (T : Theory) (budget : Nat) :
    certifyReport T budget = .accepted ↔ certify T budget = true := by
  rw [certify_unfold]
  unfold certifyReport
  cases T.wellFormed <;> cases T.encodable <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    reduceCtorEq, Bool.and_self, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true]
  generalize TableWire.input _ _ _ #[] = decoded
  rcases decoded with _ | ⟨_, rs, _⟩
  · simp only [reduceCtorEq, Bool.false_eq_true]
  · rw [← CertifiedTableReport.explain_accepted]
    dsimp only
    split <;> simp_all

/-- A `.rejected` report holds at every budget: `certify` refuses the theory
whatever the budget, so a larger one is no use. -/
theorem certifyReport_rejected {T : Theory} {budget : Nat} {check : CertifyCheck} {rule : Option Nat}
    (h : certifyReport T budget = .rejected check rule) (budget' : Nat) : certify T budget' = false := by
  rw [certify_unfold]
  unfold certifyReport at h
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.not_false,
    Bool.not_true, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, Bool.and_self, Bool.true_and] at h ⊢
  generalize TableWire.input _ _ _ #[] = decoded at h ⊢
  rcases decoded with _ | ⟨_, rs, _⟩
  · rfl
  · dsimp only at h ⊢
    split at h
    · cases h
    · cases h
    · rename_i explained
      exact CertifiedTableReport.explain_rejected explained _

/-- An `.outOfBudget` report is about the row check, and `certify` refuses the
theory at this budget. The work counter of the row check ran out
(`certifyReport_outOfBudget_exhausted`); a row check that ended with a verdict
is reported `.rejected` instead. A larger budget may still not help, for
instance when the variants of a left side are infinitely many. -/
theorem certifyReport_outOfBudget {T : Theory} {budget : Nat} {check : CertifyCheck} {rule : Option Nat}
    (h : certifyReport T budget = .outOfBudget check rule) :
    certify T budget = false ∧ check = .rowCheck := by
  rw [certify_unfold]
  unfold certifyReport at h
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.not_false,
    Bool.not_true, ↓reduceIte, reduceCtorEq, Bool.false_eq_true, Bool.and_self, Bool.true_and] at h ⊢
  generalize TableWire.input _ _ _ #[] = decoded at h ⊢
  rcases decoded with _ | ⟨_, rs, _⟩
  · cases h
  · dsimp only at h ⊢
    split at h
    · cases h
    · rename_i f explained
      obtain ⟨refused, row, _⟩ := CertifiedTableReport.explain_outOfBudget explained
      cases h
      exact ⟨refused, row⟩
    · cases h

/-- An `.outOfBudget` report says that the work counter ran out: the table of
the theory decodes, and the row check of one of the strategies of the
certifier (`CertifiedTable.strategies`), whose other checks pass, gives no
verdict within the counter of the budget (`CertifiedTableReport.Exhausted`). -/
theorem certifyReport_outOfBudget_exhausted {T : Theory} {budget : Nat} {check : CertifyCheck}
    {rule : Option Nat} (h : certifyReport T budget = .outOfBudget check rule) :
    ∃ d rs q, TableWire.input
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).ds
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).ns
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).es
        #[] = some ⟨d, rs, q⟩ ∧
      ∃ st ∈ CertifiedTable.strategies rs, CertifiedTableReport.Exhausted st (clamp budget).toNat := by
  unfold certifyReport at h
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.not_false,
    Bool.not_true, ↓reduceIte, reduceCtorEq, Bool.false_eq_true] at h
  split at h
  · cases h
  · rename_i d rs q decoded
    split at h
    · cases h
    · rename_i f explained
      obtain ⟨_, _, st, mem, _, exhausted⟩ := CertifiedTableReport.explain_outOfBudget explained
      exact ⟨d, rs, q, decoded, st, mem, exhausted⟩
    · cases h

/-- `.malformed` exactly when the theory is not well formed. -/
theorem certifyReport_malformed (T : Theory) (budget : Nat) :
    (∃ rule, certifyReport T budget = .malformed rule) ↔ T.wellFormed = false := by
  unfold certifyReport
  cases T.wellFormed <;> cases T.encodable <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    CertifyReport.malformed.injEq, exists_eq', Bool.false_eq_true, reduceCtorEq, exists_const,
    Bool.true_eq_false, iff_false, not_exists]
  generalize TableWire.input _ _ _ #[] = decoded
  rcases decoded with _ | ⟨_, rs, _⟩
  · simp only [reduceCtorEq, not_false_eq_true, implies_true]
  · dsimp only
    split <;> simp only [reduceCtorEq, not_false_eq_true, implies_true]

/-- `.tooLarge` exactly when the theory is well formed and its table does not
fit in words. -/
theorem certifyReport_tooLarge (T : Theory) (budget : Nat) :
    certifyReport T budget = .tooLarge ↔ T.wellFormed = true ∧ T.encodable = false := by
  unfold certifyReport
  cases T.wellFormed <;> cases T.encodable <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    reduceCtorEq, Bool.false_eq_true, and_self, and_true, and_false, Bool.true_eq_false]
  generalize TableWire.input _ _ _ #[] = decoded
  rcases decoded with _ | ⟨_, rs, _⟩
  · simp only [reduceCtorEq]
  · dsimp only
    split <;> simp only [reduceCtorEq]

end TamarinAlgebra.Api
