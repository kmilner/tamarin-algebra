import Tamarin.CheckedFactoring
import Tamarin.HomogeneousContract

/-! Compose a checked free factor and a homogeneous AC solver at the level of
the original sorted query. The residual graph and the coefficient matrix must
represent the same rows. A residual witness is shared across the entire arm. -/
namespace Tamarin.FactoredAC
open ACSystem Homogeneous
variable {sig : Signature}

/-- All root arrays address the same node graph. Each is interpreted against
the original equations, the proposed factor, or the *same* AC rows used to
count the matrix. These conditions concern only identities and term layout. -/
structure Input (sig : Signature) where
  codec : WholeProblem.Codec sig
  decls : Array UInt64
  nodes : Array (Array UInt64)
  original : Array UInt64
  bindings : Array UInt64
  residual : Array UInt64

def Input.Represents (g : Input sig) (p : Problem sig) (θ : Substitution sig) (q : Problem sig) : Prop :=
  ∀ ds trees os bs rs,
    Whole.declarations g.decls.toList = some ds → Whole.decodeNodes ds g.nodes = some trees →
    Whole.readEquations trees g.original.toList = some os → Whole.readEquations trees g.bindings.toList = some bs →
    Whole.readEquations trees g.residual.toList = some rs →
    CheckedFactoring.Rows g.codec p os ∧ CheckedFactoring.Rows g.codec q rs ∧
      ∃ keys : List Variable, CheckedFactoring.Rows g.codec (CheckedFactoring.bindingProblem θ keys) bs ∧
        ∀ v, v ∉ keys → θ.image v = .var v

end Tamarin.FactoredAC
