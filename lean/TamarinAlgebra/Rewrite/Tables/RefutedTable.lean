import TamarinAlgebra.Rewrite.Tables.CheckedReduction
import TamarinAlgebra.Variants.ConstructorVariants
import TamarinAlgebra.Rewrite.Tables.TableAmbient
import TamarinAlgebra.Wire.TableWire

/-! A refutation of convergence: a term with two reachable irreducible
reducts that differ modulo the declared C and AC laws. Confluence joins any two
reducts of one term, and a reduct of an irreducible term is that term modulo
those laws, so such a term shows that the table is not a canonical
presentation. Termination plays no part in the argument.

The search tries the left side of every rule, which is where a rule overlaps
itself or another rule at the root, for instance a rule whose left side has an
AC product that the left side matches in two ways. On each, the checked
reducer's preflight (`CheckedReduction.affordable`) bounds the depth and the
size of the rewrite tree by the work allowance before any successor is
listed; a candidate it refuses is skipped. The conflict itself is decided by
`CheckedReduction.ambiguous`, whose soundness is proved without any property
of the table beyond range restriction, so nothing about the search needs to be
trusted. -/
namespace TamarinAlgebra.RefutedTable
open Rewriting MaudeOperations
variable {s : Signature}

/-- Two reachable normal forms that differ modulo B refute confluence. -/
theorem not_canonical {rs : Problem s} {t : Term s} (conflict : CheckedReduction.Conflicting rs t) :
    ¬ CanonicalPresentation (ruleRoot rs) := by
  intro can
  obtain ⟨a,b,⟨ra,na,_⟩,⟨rb,nb,_⟩,differ⟩ := conflict
  obtain ⟨w,aw,bw⟩ := can.confluent ra rb
  exact differ ((normal_reduces_equiv aw na).trans (normal_reduces_equiv bw nb).symm)

section
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- Whether `t` has two different irreducible reducts, deciding it only when
every rewrite path from `t` is shorter than `work` and the whole rewrite tree
fits in the allowance `work` of `CheckedReduction.affordable`. -/
def conflict (rs : Problem s) (work : Nat) (t : Term s) : Bool :=
  CheckedReduction.affordable rs work work t && CheckedReduction.ambiguous rs work t

/-- The terms tried: the left side of each rule. -/
def candidates (rs : Problem s) : List (Term s) := rs.map (·.lhs)

def refutes (rs : Problem s) (work : Nat) : Bool :=
  CheckedReduction.rangeBound rs && (candidates rs).any (conflict rs work)

theorem refutes_conflicting {rs : Problem s} {work : Nat} (hit : refutes rs work = true) :
    ∃ t, CheckedReduction.Conflicting rs t := by
  obtain ⟨bounded,found⟩ := Bool.and_eq_true_iff.mp hit
  have bound := (CheckedReduction.rangeBound_iff rs).mp bounded
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp found
  exact ⟨t,CheckedReduction.ambiguous_sound bound work t (Bool.and_eq_true_iff.mp ok).2⟩

theorem refutes_sound {rs : Problem s} {work : Nat} (hit : refutes rs work = true) :
    ¬ CanonicalPresentation (ruleRoot rs) := by
  obtain ⟨t,c⟩ := refutes_conflicting hit
  exact not_canonical c

end

/-! ## The packet of a table -/

/-- `true` when the table of the packet decodes and the search above finds a
conflict in its rules over the dictionary of the packet extended by all
ambient names, the presentation that `CertifiedTableWire.Certified` speaks of. -/
def run (ds : Array UInt64) (ns : Array (Array UInt64)) (rules : Array UInt64) (fuel : UInt64) : Bool :=
  match TableWire.input ds ns rules #[] with
  | none => false
  | some ⟨_,rs,_⟩ => refutes (TableAmbient.liftRules rs) fuel.toNat

theorem sound {ds ns es fuel} (hit : run ds ns es fuel = true) :
    ∃ d rs, TableWire.input ds ns es #[] = some ⟨d,rs,[]⟩ ∧
      ¬ CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) := by
  cases decoded : TableWire.input ds ns es #[] with
  | none => simp [run,decoded] at hit
  | some packet =>
    obtain ⟨d,rs,q⟩ := packet
    rw [run,decoded] at hit
    exact ⟨d,rs,decoded.symm.trans (TableWire.withoutObservations decoded),refutes_sound hit⟩

end TamarinAlgebra.RefutedTable
