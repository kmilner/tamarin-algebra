import TamarinAlgebra.Match.MatchingConjunction
import TamarinAlgebra.Rewrite.RootNormalForms
import TamarinAlgebra.Core.VariablePermutation

namespace TamarinAlgebra.Rewriting.RootExclusion
open ConstructorVariants

variable {s : Signature}

/-- A rule variable can match a subject headed by any operator. Only an
application in the pattern requires a particular operator at that position. -/
def required (code : Head s → UInt64) (t : Term s) : UInt64 :=
  match t with
  | .var _ | .atom _ => 0
  | _ => code (head t)

end TamarinAlgebra.Rewriting.RootExclusion
