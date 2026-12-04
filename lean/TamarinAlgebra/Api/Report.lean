import TamarinAlgebra.Api

/-! What `Api.certifyReport` says about `Api.certify`. These theorems are not
statements of the contract (`TamarinAlgebra/Contract.lean`, pinned by the
audit): pinning them would pin the explanation and, through it, the checks of
the certifier, which are implementation code that may change in place. -/
namespace TamarinAlgebra.Api

private theorem certify_unfold (T : Theory) (budget : Nat) :
    certify T budget = (T.wellFormed && T.encodable &&
      let p := TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules
      match TableWire.input p.ds p.ns p.es #[] with
      | none => false
      | some ⟨_, rs, _⟩ => CertifiedTable.admits rs (clamp budget).toNat) := rfl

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
theory at this budget. The row check of each strategy that failed it this way
stopped at a limit of the budget on every row that failed it
(`CertifiedTableReport.explain_outOfBudget`): a failure that no budget changes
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
