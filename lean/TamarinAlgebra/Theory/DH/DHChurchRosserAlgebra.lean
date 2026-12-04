import TamarinAlgebra.Theory.DH.DHCanonical
import TamarinAlgebra.Rewrite.NormalAlgebra

namespace TamarinAlgebra.Rewriting.DHPeer.ChurchRosser
export NormalAlgebra (representative representative_class Value value value_rep)
variable {sig : Signature}

/-- The normal-class product interpreted by the DH multiplication symbol. -/
abbrev Product (s : Symbols sig) (R : Root sig) := NormalAlgebra.Product s.mul R

end TamarinAlgebra.Rewriting.DHPeer.ChurchRosser
