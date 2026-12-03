import TamarinAlgebra.Theory.MatchingSignatureExtension
import TamarinAlgebra.Wire.TotalUnifyPacket
import TamarinAlgebra.Maude.MaudeOperations

/-! The table packet declares all operators in the Tamarin module. Callers
can also choose arbitrary names, including names absent from the packet.
Run table commands in this full atom universe, and verify that the concrete
reply mentions only names the Rust dictionary can reconstruct. -/
namespace TamarinAlgebra.TableAmbient
open TotalUnifyWire SignatureExtension Rewriting

abbrev atoms : Signature where
  FreeSym := Empty
  CSym := Empty
  ACSym := Empty
  Atom := Nat × SortId
  arity := Empty.elim
  inputSort := fun f => nomatch f
  outputSort := Empty.elim
  cSort := Empty.elim
  acSort := Empty.elim
  atomSort := Prod.snd

abbrev sig (d : Dictionary) := joined d.sig atoms
variable {d : Dictionary}

def liftTerm (t : Term d.sig) : Term (sig d) := embed atoms t

def liftRules (rs : Problem d.sig) : Problem (sig d) := query atoms rs

def projectSubst (σ : Substitution (sig d)) : Substitution d.sig := restrictSubst σ

/-- The common substitution wire uses equation roots to enumerate all
observed variables. A variant tuple observes both occurrences identically. -/
def observations {s : Signature} (q : List (Term s)) : Problem s := q.map fun t => ⟨t,t⟩

private def known : Term (sig d) → Bool
  | .var _ => true
  | .atom (.inl _) => true
  | .atom (.inr _) => false
  | .free (.inl _) as => (List.ofFn fun i => known (as i)).all id
  | .free (.inr f) _ => nomatch f
  | .ac (.inl _) a b | .comm (.inl _) a b => known a && known b
  | .ac (.inr f) _ _ | .comm (.inr f) _ _ => nomatch f

private def imagesKnown (q : List (Term d.sig)) (rows : List (Variant (sig d))) :=
  rows.all fun a => (observations q).variables.all fun v => known (a.subst.image v)

def emit (q : List (Term d.sig)) (rows : List (Variant (sig d))) : Option (Array (Array UInt64)) :=
  if imagesKnown q rows then pack (observations q) (rows.map fun a => projectSubst a.subst)
  else none

end TamarinAlgebra.TableAmbient
