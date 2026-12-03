import TamarinAlgebra.Variants.Check.VariantCertificate
import TamarinAlgebra.Rewrite.Tables.TableAmbient
import TamarinAlgebra.Wire.TableWire
import TamarinAlgebra.Spec.Wire.Tables

/-! Numeric interface to the variant certificate checker. The packet is a
table packet with observation roots, plus one row per proposed variant. A row
lists node pairs: a variable node followed by the node of its image. A
variable that is not listed keeps itself. Status 1 accepts the family, status
2 rejects it with a reason and a member index, status 3 reports an exhausted
budget, and status 0 denotes a malformed packet. No other reply accepts. -/
namespace TamarinAlgebra.VariantCheckWire
open TotalUnifyWire Rewriting MaudeOperations

def input (decls : Array UInt64) (nodes : Array (Array UInt64)) (pairs observed : Array UInt64)
    (family : Array (Array UInt64)) :
    Option ((d : Dictionary) × List (Equation d.sig) × List (Term d.sig) × List (Substitution d.sig)) := do
  let ⟨d,ts⟩ ← graph decls nodes
  let rules ← equations ts pairs.toList
  let terms ← observed.toList.mapM fun id => ts[id.toNat]?
  let members ← family.toList.mapM fun row => (equations ts row.toList).bind assign
  return ⟨d,rules,terms,members⟩

def reply : VariantCertificate.Verdict → Array (Array UInt64)
  | .accepted => #[#[1]]
  | .rejected reason index => #[#[2,UInt64.ofNat reason,UInt64.ofNat index]]
  | .exhausted => #[#[3]]

theorem reply_accepted {v : VariantCertificate.Verdict} (h : reply v = #[#[1]]) : v = .accepted := by
  cases v with
  | accepted => rfl
  | rejected reason index => simp [reply] at h
  | exhausted => simp [reply] at h

variable [Interrupt]

def run (ds : Array UInt64) (ns : Array (Array UInt64)) (rules roots : Array UInt64)
    (family : Array (Array UInt64)) (fuel work : UInt64) : Array (Array UInt64) :=
  match input ds ns rules roots family with
  | none => #[#[0]]
  | some ⟨_,rs,q,members⟩ =>
    reply (VariantCertificate.check (TableAmbient.liftRules rs) (q.map TableAmbient.liftTerm)
      (members.map (SignatureExtension.liftSubst TableAmbient.atoms)) fuel.toNat work.toNat)

end TamarinAlgebra.VariantCheckWire
