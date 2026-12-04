import TamarinAlgebra.AC.System.FlatAC
import TamarinAlgebra.Spec.Models

namespace TamarinAlgebra

/-- B never changes a term's outer constructor, even through transitive
sequences of equations in subterms. Useful for matching and branch joins. -/
theorem EquivB.head_eq {sig : Signature} {a b : Term sig} (h : EquivB a b) :
    (headModel sig).eval Head.var a = (headModel sig).eval Head.var b :=
  h.eval_eq _ _

end TamarinAlgebra
