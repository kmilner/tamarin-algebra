import TamarinRuntime.Whole

/-! Check a proposed free factor and residual system against the original
request. All three systems use pairs of roots in a single declared graph.
Bounds on free decomposition limit work; unresolved shells remain equations. -/
namespace Tamarin.FactorCheck
open Whole

abbrev Equations := List (Tree × Tree)

end Tamarin.FactorCheck
