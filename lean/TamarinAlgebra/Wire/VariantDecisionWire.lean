import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Variants.Check.VariantClosed
import TamarinAlgebra.Spec.Wire.VariantDecision

/-! The exported variant checkers reply only as `VariantCheckWire.Decision`
(`Spec/Wire/VariantDecision.lean`) allows. On a range-restricted canonical
presentation the terms the check normalizes have bounded rewrite paths, so
any wire depth that covers those paths suffices without a work limit.
The mathematical bound from `VariantCertificate.decides` may exceed UInt64. -/
namespace TamarinAlgebra.VariantCheckWire
open Rewriting MaudeOperations VariantCertificate
variable [Interrupt]

omit [Interrupt] in
theorem reply_exhausted {v : Verdict} (h : reply v = #[#[3]]) : v = .exhausted := by
  cases v with
  | accepted => simp [reply] at h
  | rejected reason index => simp [reply] at h
  | exhausted => rfl

omit [Interrupt] in
theorem reply_rejected {v : Verdict} {reason index : UInt64} (h : reply v = #[#[2,reason,index]]) :
    ∃ r i, v = .rejected r i ∧ reason = UInt64.ofNat r ∧ index = UInt64.ofNat i := by
  cases v with
  | accepted => simp [reply] at h
  | rejected r i =>
    simp [reply] at h
    exact ⟨r,i,rfl,h.1.symm,h.2.symm⟩
  | exhausted => simp [reply] at h

theorem decision {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym]
    [DecidableEq s.Atom] (rules : List (Equation s)) (q : List (Term s))
    (family : List (Substitution s)) :
    Decision rules q family fun fuel work => reply (check rules q family fuel.toNat work.toNat) where
  closed := fun _ _ canonical ok => accepted_closed canonical (reply_accepted ok)
  accepts := by
    intro bound canonical fuel deep
    change reply (check rules q family fuel.toNat 0) ≠ _ ∧
      (_ → reply (check rules q family fuel.toNat 0) = _)
    have done : check rules q family fuel.toNat 0 ≠ .exhausted := by
      intro out
      rcases exhausted_cases canonical out with ⟨t,needed,long⟩ | ⟨limited,_⟩
      · exact long (deep t needed)
      · exact limited rfl
    refine ⟨fun out => done (reply_exhausted out), fun closed => ?_⟩
    cases h : check rules q family fuel.toNat 0 with
    | accepted => rfl
    | exhausted => exact (done h).elim
    | rejected reason i =>
      exfalso
      rcases rejected_cases canonical h with ⟨_,σ,at_i,bad⟩ | ⟨_,bad⟩ | ⟨_,σ,at_i,bad⟩ | ⟨_,bad⟩
      · exact bad (closed.normal σ (List.mem_of_getElem? at_i))
      · exact bad closed.start
      · exact bad (closed.step σ (List.mem_of_getElem? at_i))
      · exact bad ⟨bound,(nonvar_iff _).mp (nonvar_canonical canonical)⟩
  exhausts := by
    intro fuel work canonical out
    rcases exhausted_cases canonical (reply_exhausted out) with long | ⟨limited,short⟩
    · exact .inl long
    · exact .inr ⟨fun zero => limited (by rw [zero]; rfl),short⟩
  rejects := by
    intro fuel work reason index canonical out
    obtain ⟨r,i,verdict,rfl,rfl⟩ := reply_rejected out
    refine ⟨i,rfl,?_⟩
    rcases rejected_cases canonical verdict with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact .inl ⟨rfl,h⟩
    · exact .inr (.inl ⟨rfl,h⟩)
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    · exact .inr (.inr (.inr ⟨rfl,h⟩))

end TamarinAlgebra.VariantCheckWire

namespace TamarinAlgebra.SessionVariantCheckWire
open Rewriting MaudeOperations VariantCertificate TableAmbient
variable [Interrupt]

/-- The replies of the session checker decide closedness of the family that
the further rows denote. -/
def Decides (kernel : Kernel) : Prop :=
  ∀ ds ns es extra roots family d rs q members,
    input ds ns es extra roots family = some ⟨d,rs,q,members⟩ →
    VariantCheckWire.Decision (liftRules rs) q members
      fun fuel work => kernel ds ns es extra roots family fuel work

theorem decides : Decides run := by
  intro ds ns es extra roots family d rs q members decoded
  have same : (fun fuel work => run ds ns es extra roots family fuel work) = fun fuel work =>
      VariantCheckWire.reply (check (liftRules rs) q members fuel.toNat work.toNat) := by
    funext fuel work
    simp only [run_eq,decoded]
  rw [same]
  exact VariantCheckWire.decision _ _ _

end TamarinAlgebra.SessionVariantCheckWire
