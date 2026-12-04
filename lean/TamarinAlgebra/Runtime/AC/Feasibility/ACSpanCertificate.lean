import TamarinAlgebra.Runtime.AC.Feasibility.ACLowRank
import TamarinAlgebra.Runtime.AC.Feasibility.ACSeparation

namespace TamarinAlgebra.ACBasis.SpanCertificate
open ACFeasibility
variable {n : Nat}

structure Certificate where
  scale : Int
  weights : List Int
  deriving Repr, BEq

abbrev ZRow (n : Nat) := Vector Int n

def signed (r : Row n) : ZRow n := Vector.ofFn (LowRank.coeff r)

def linear : List Int → List (ZRow n) → Fin n → Int
  | w :: ws,r :: rs,i => w*r[i] + linear ws rs i
  | _,_,_ => 0

def pivot (p : ZRow n) : Option (Fin n) :=
  (List.finRange n).find? fun i => p[i] != 0

def bounded (p : ZRow n) : Bool := p.toArray.all fun z => z.natAbs < 2^256

/-- Eliminate one column by integer cross multiplication. The pivot may
have either sign. Its row remains available when lifting the certificate. -/
def eliminate (p : ZRow n) (j : Fin n) (t : ZRow n) : ZRow n :=
  Vector.ofFn fun i => p[j]*t[i] - t[j]*p[i]

def lift (p : ZRow n) (j : Fin n) (rs : List (ZRow n)) (q : ZRow n) (c : Certificate) : Certificate :=
  let u := p[j]
  ⟨c.scale*u, (c.scale*q[j] - linear c.weights rs j) :: c.weights.map (u*·)⟩

def dimensions (n m : Nat) : Bool :=
  decide (n ≤ 4096 ∧ m ≤ 64 ∧ (n+1)*(m+1)*(m+1) ≤ 524288)

end TamarinAlgebra.ACBasis.SpanCertificate
