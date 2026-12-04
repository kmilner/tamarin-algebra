import TamarinAlgebra.Core.Cancellation
import TamarinAlgebra.Core.Unification
import TamarinAlgebra.Runtime.Wire.Trees

/-! Semantic interpretation of request-local term identities at the whole-problem boundary. -/
namespace TamarinAlgebra.WholeProblem
open Whole
variable {sig : Signature}

structure Names (α : Type) where
  put : α → UInt64
  get : UInt64 → Option α

structure Codec (sig : Signature) where
  vars : Names Variable
  atoms : Names sig.Atom
  frees : Names sig.FreeSym
  comms : Names sig.CSym
  acs : Names sig.ACSym

def sortWord : SortId → UInt64
  | .pub => 0 | .fresh => 1 | .msg => 2 | .node => 3 | .nat => 4

def encode (c : Codec sig) : Term sig → Tree
  | .var v => .leaf 0 (c.vars.put v) (sortWord v.sort)
  | .atom a => .leaf 1 (c.atoms.put a) (sortWord (sig.atomSort a))
  | .free f args => .app 2 (c.frees.put f) (List.ofFn (fun i => encode c (args i)))
  | .comm f a b => .app 3 (c.comms.put f) [encode c a, encode c b]
  | .ac f a b => .app 4 (c.acs.put f) [encode c a, encode c b]

def Live (c : Codec sig) : Term sig → Prop
  | .var v => c.vars.get (c.vars.put v) = some v
  | .atom a => c.atoms.get (c.atoms.put a) = some a
  | .free f args => c.frees.get (c.frees.put f) = some f ∧ ∀ i, Live c (args i)
  | .comm f a b => c.comms.get (c.comms.put f) = some f ∧ Live c a ∧ Live c b
  | .ac f a b => c.acs.get (c.acs.put f) = some f ∧ Live c a ∧ Live c b

abbrev key (c : Codec sig) (t : Term sig) := canonical (encode c t)

open Cancellation

/- A rigid graph term has the same value in any two independent row substitutions. -/

end TamarinAlgebra.WholeProblem
