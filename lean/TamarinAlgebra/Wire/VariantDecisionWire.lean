import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Variants.Check.VariantClosed
import TamarinAlgebra.Spec.Wire.VariantDecision

/-! The exported variant checkers reply only as `VariantCheckWire.Decision`
(`Spec/Wire/VariantDecision.lean`) allows. On a range-restricted canonical
presentation the terms the check normalizes have bounded rewrite paths, so
there is a depth from which a call without a work limit never replies with
status 3 and accepts every closed family. -/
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
    intro bound canonical
    obtain ⟨k,enough⟩ := decides bound canonical q family
    refine ⟨k,fun fuel large => ⟨fun out => (enough fuel.toNat large).1 (reply_exhausted out),
      fun closed => ?_⟩⟩
    change reply (check rules q family fuel.toNat 0) = _
    rw [(enough fuel.toNat large).2.mpr closed]
    rfl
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
