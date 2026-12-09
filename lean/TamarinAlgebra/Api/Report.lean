import TamarinAlgebra.Api

/-! What `Api.certifyReport` says about `Api.certify`. These theorems are not
statements of the contract (`TamarinAlgebra/Contract.lean`, pinned by the
audit): pinning them would pin the explanation and, through it, the checks of
the certifier, which are implementation code that may change in place. CI replays this
module in the kernel from an empty environment (`leanchecker --fresh`), as it
does the contract. -/
namespace TamarinAlgebra.Api

private theorem certify_unfold (T : Theory) (budget : Nat) :
    certify T budget = (if T.wellFormed && T.encodable then
      let p := TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules
      match TableWire.input p.ds p.ns p.es #[] with
      | none => .rejected
      | some ⟨_, rs, _⟩ => CertifiedTable.verdict rs (clamp budget).toNat
    else .rejected) := by
  unfold certify Executable.theoryCertify Executable.certifyTable
  simp only [CertifiedTableWire.run_eq]
  rfl

/-- The report gives the verdict of `certify`: `.accepted` exactly when
`certify` accepts, `.outOfBudget` exactly when `certify` is out of budget, and
`.malformed`, `.tooLarge` and `.rejected` exactly when `certify` rejects. -/
theorem certifyReport_verdict (T : Theory) (budget : Nat) :
    (certifyReport T budget).verdict = certify T budget := by
  rw [certify_unfold]
  unfold certifyReport
  cases T.wellFormed <;> cases T.encodable <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true]
  all_goals try rfl
  generalize TableWire.input _ _ _ #[] = decoded
  rcases decoded with _ | ⟨_, rs, _⟩
  · rfl
  · dsimp only
    rw [← CertifiedTableReport.explain_verdict]
    split <;> rename_i explained <;> simp [explained, CertifyReport.verdict,
      CertifiedTableReport.Outcome.verdict]

/-- The report is `.accepted` exactly when `certify` accepts. -/
theorem certifyReport_accepted (T : Theory) (budget : Nat) :
    certifyReport T budget = .accepted ↔ certify T budget = .accepted := by
  rw [← certifyReport_verdict]
  cases certifyReport T budget <;> simp [CertifyReport.verdict]

/-- A `.rejected` report is a rejection by `certify`, which no budget changes
(`Api.certify_rejected`). -/
theorem certifyReport_rejected {T : Theory} {budget : Nat} {check : CertifyCheck} {rule : Option Nat}
    (h : certifyReport T budget = .rejected check rule) : certify T budget = .rejected := by
  rw [← certifyReport_verdict, h]
  rfl

/-- A `.malformed` report is a rejection by `certify`. -/
theorem certifyReport_malformed_rejected {T : Theory} {budget : Nat} {rule : Option Nat}
    (h : certifyReport T budget = .malformed rule) : certify T budget = .rejected := by
  rw [← certifyReport_verdict, h]
  rfl

/-- A `.tooLarge` report is a rejection by `certify`. -/
theorem certifyReport_tooLarge_rejected {T : Theory} {budget : Nat} (h : certifyReport T budget = .tooLarge) :
    certify T budget = .rejected := by
  rw [← certifyReport_verdict, h]
  rfl

/-- `certify` is out of budget exactly when the report is `.outOfBudget`. -/
theorem certifyReport_outOfBudget_iff (T : Theory) (budget : Nat) :
    certify T budget = .outOfBudget ↔ ∃ check rule hint, certifyReport T budget = .outOfBudget check rule hint := by
  rw [← certifyReport_verdict]
  cases certifyReport T budget <;> simp [CertifyReport.verdict]

/-- An `.outOfBudget` report is about the row check, and `certify` is out of
budget. The work counter of the row check ran out
(`certifyReport_outOfBudget_exhausted`); a row check that ended with a verdict
is reported `.rejected` instead. A larger budget may still not help, for
instance when the variants of a left side are infinitely many. -/
theorem certifyReport_outOfBudget {T : Theory} {budget : Nat} {check : CertifyCheck} {rule : Option Nat}
    {hint : Option (CertifyCheck × Option Nat)} (h : certifyReport T budget = .outOfBudget check rule hint) :
    certify T budget = .outOfBudget ∧ check = .rowCheck := by
  refine ⟨by rw [← certifyReport_verdict, h]; rfl, ?_⟩
  unfold certifyReport at h
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.not_false,
    Bool.not_true, ↓reduceIte, reduceCtorEq, Bool.false_eq_true] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i f explained
      cases h
      exact (CertifiedTableReport.explain_outOfBudget explained).2.1
    · cases h

/-- An `.outOfBudget` report says that the work counter ran out: the table of
the theory decodes, and the row check of one of the strategies of the
certifier (`CertifiedTable.strategies`), whose other checks pass, gives no
verdict within the counter of the budget (`CertifiedTableReport.Exhausted`). -/
theorem certifyReport_outOfBudget_exhausted {T : Theory} {budget : Nat} {check : CertifyCheck}
    {rule : Option Nat} {hint : Option (CertifyCheck × Option Nat)}
    (h : certifyReport T budget = .outOfBudget check rule hint) :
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

/-- A hint on an `.outOfBudget` report is a finding of the refuter of
`tamarin_theory_refute`, and sound in the sense of `theoryRefute_sound`: the
check it names is `confluence`, the table of the theory decodes, and its rules
are not a canonical presentation, so no budget will certify the theory. The
hint is a diagnosis only: it does not change the verdict
(`certifyReport_verdict`), and `none` says nothing. -/
theorem certifyReport_outOfBudget_hint {T : Theory} {budget : Nat} {check : CertifyCheck}
    {rule : Option Nat} {hint : CertifyCheck × Option Nat}
    (h : certifyReport T budget = .outOfBudget check rule (some hint)) :
    hint.1 = .confluence ∧ ∃ d rs q, TableWire.input
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).ds
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).ns
        (TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules).es
        #[] = some ⟨d, rs, q⟩ ∧
      ¬ MaudeOperations.CanonicalPresentation (Rewriting.ruleRoot (TableAmbient.liftRules rs)) := by
  unfold certifyReport at h
  cases wf : T.wellFormed <;> cases enc : T.encodable <;> simp only [wf, enc, Bool.not_false,
    Bool.not_true, ↓reduceIte, reduceCtorEq, Bool.false_eq_true] at h
  split at h
  · cases h
  · rename_i d rs q decoded
    split at h
    · cases h
    · rename_i f g explained
      obtain ⟨-, -, hinted⟩ := CertifyReport.outOfBudget.inj h
      rw [CertifiedTableReport.explain_outOfBudget_hint explained] at hinted
      obtain ⟨g', found, rfl⟩ := Option.map_eq_some_iff.mp hinted
      exact ⟨(CertifiedTableReport.refuted_sound found).1, d, rs, q, decoded,
        (CertifiedTableReport.refuted_sound found).2⟩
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
