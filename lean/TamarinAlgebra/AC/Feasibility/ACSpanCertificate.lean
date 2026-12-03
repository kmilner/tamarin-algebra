import TamarinAlgebra.Runtime.AC.Feasibility.ACSpanCertificate
import TamarinAlgebra.AC.Feasibility.ACSeparation

namespace TamarinAlgebra.ACBasis.SpanCertificate
open ACFeasibility
variable {n : Nat}

/-- An integral multiple of the requested row equals a signed combination
of precisely the supplied original rows, column by column. -/
def Valid (rs : List (Row n)) (q : Row n) (c : Certificate) : Prop :=
  c.scale ≠ 0 ∧ c.weights.length = rs.length ∧ ∀ i,
    c.scale * LowRank.coeff q i = Separation.combination (c.weights.zip rs) i

def Witness (rs : List (ZRow n)) (q : ZRow n) (c : Certificate) : Prop :=
  c.scale ≠ 0 ∧ c.weights.length = rs.length ∧ ∀ i, c.scale*q[i] = linear c.weights rs i

private theorem linear_original (ws : List Int) (rs : List (Row n)) (i : Fin n) :
    linear ws (rs.map signed) i = Separation.combination (ws.zip rs) i := by
  induction ws generalizing rs with
  | nil => rfl
  | cons w ws ih =>
    cases rs with
    | nil => rfl
    | cons r rs => simp [linear,signed,Separation.combination,LowRank.coeff,ih]

theorem original (rs : List (Row n)) (q : Row n) (c : Certificate) :
    Witness (rs.map signed) (signed q) c ↔ Valid rs q c := by
  simp [Witness,Valid,signed,linear_original]

private theorem scaled (ws : List Int) (rs : List (ZRow n)) (u : Int) (i : Fin n) :
    linear (ws.map (u*·)) rs i = u * linear ws rs i := by
  induction ws generalizing rs with
  | nil => simp [linear]
  | cons w ws ih =>
    cases rs with
    | nil => simp [linear]
    | cons r rs => simp only [List.map_cons,linear,ih]; grind

private theorem eliminated (p : ZRow n) (j : Fin n) (ws : List Int) (rs : List (ZRow n)) (i : Fin n) :
    linear ws (rs.map (eliminate p j)) i = p[j]*linear ws rs i - p[i]*linear ws rs j := by
  induction ws generalizing rs with
  | nil => simp [linear]
  | cons w ws ih =>
    cases rs with
    | nil => simp [linear]
    | cons r rs => simp only [List.map_cons,linear,eliminate,ih]; grind

theorem drop_pivot (p : ZRow n) (j : Fin n) (q : ZRow n) (rs : List (ZRow n))
    {c} (h : Witness (p::rs) q c) :
    ∃ d, Witness (rs.map (eliminate p j)) (eliminate p j q) d := by
  obtain ⟨nz,len,eq⟩ := h
  cases e : c.weights with
  | nil => simp [e] at len
  | cons w ws =>
    refine ⟨⟨c.scale,ws⟩,nz,by simpa [e] using len,?_⟩
    intro i
    have hi := eq i
    have hj := eq j
    simp only [e,linear] at hi hj
    simp only [eliminated,eliminate]
    grind

theorem lift_witness (p : ZRow n) (j : Fin n) (nz : p[j] ≠ 0) (rs : List (ZRow n))
    (q : ZRow n) {c} (h : Witness (rs.map (eliminate p j)) (eliminate p j q) c) :
    Witness (p::rs) q (lift p j rs q c) := by
  obtain ⟨nonzero,len,eq⟩ := h
  refine ⟨Int.mul_ne_zero nonzero nz,by simpa [lift] using len,?_⟩
  intro i
  have hi := eq i
  simp only [eliminated,eliminate] at hi
  simp only [lift,linear,scaled]
  grind

theorem no_pivot (p : ZRow n) : pivot p = none ↔ ∀ i : Fin n, p[i] = 0 := by
  simp [pivot,List.find?_eq_none]

/-- A fixed arithmetic work envelope on the input tableau. Each column
available as a pivot is allowed by this specification. Arrays admitted
at one stage must also fit before their entries can be multiplied again. -/
def StageWithin : Nat → List (ZRow n) → ZRow n → Prop
  | k,rs,q =>
    (∀ r ∈ q::rs, ∀ i : Fin n, r[i].natAbs < 2^256) ∧
      match k,rs with
      | k+1,p::ps =>
        ((∀ i : Fin n, p[i] = 0) → StageWithin k ps q) ∧
        ∀ j : Fin n, p[j] ≠ 0 →
          StageWithin k (ps.map fun r => Vector.ofFn (fun i => p[j]*r[i] - r[j]*p[i]))
            (Vector.ofFn fun i => p[j]*q[i] - q[j]*p[i])
      | _,_ => True

def Within (rs : List (Row n)) (q : Row n) : Prop :=
  n ≤ 4096 ∧ rs.length ≤ 64 ∧ (n+1)*(rs.length+1)*(rs.length+1) ≤ 524288 ∧
    StageWithin rs.length (rs.map fun r => Vector.ofFn (LowRank.coeff r)) (Vector.ofFn (LowRank.coeff q))

end TamarinAlgebra.ACBasis.SpanCertificate
