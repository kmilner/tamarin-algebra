import Tamarin.FactoredUnification
import Tamarin.WholeContract
import TamarinRuntime.FactorCheck

/-! Refine an accepted shared-graph factoring certificate to sorted Tamarin
substitutions. The representation conditions describe concrete terms and
images, independently of which assignments solve the equations. -/
namespace Tamarin.CheckedFactoring
open Cancellation Whole WholeProblem FactorCheck
variable {sig : Signature}

structure Rows (c : Codec sig) (p : Problem sig) (rows : Equations) : Prop where
  layout : RowLayout (encodeRows c p) rows
  faithful : Faithful c p

/-- A sparse substitution as variable/image equations. The domain can be an
overapproximation (explicit identity images are harmless). -/
def bindingProblem (θ : Substitution sig) (keys : List Variable) : Problem sig :=
  keys.map fun v => ⟨.var v, θ.image v⟩

end Tamarin.CheckedFactoring
