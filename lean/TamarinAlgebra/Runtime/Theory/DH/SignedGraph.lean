import TamarinAlgebra.Runtime.AC.Homogeneous.Homogeneous
import Std.Data.HashSet.Basic

/-! Numeric signed-product expressions and the finite branch layouts used by
the semantic specification and the bounded in-process backend. -/
namespace TamarinAlgebra.Rewriting.DHPeer.SignedMatrix
open ACBasis
variable {n : Nat}

inductive Expr (n : Nat) where
  | input (i : Fin n)
  | unit
  | mul (a b : Expr n)
  | inv (a : Expr n)

def add (a b : Vec n) : Vec n := fun i => a i + b i

def Expr.weights (negative : Fin n → Bool) : Expr n → Vec n × Vec n
  | .input i => if negative i then (fun _ => 0,spike i 1) else (spike i 1,fun _ => 0)
  | .unit => (fun _ => 0,fun _ => 0)
  | .inv a => (a.weights negative).swap
  | .mul a b => (add (a.weights negative).1 (b.weights negative).1,
    add (a.weights negative).2 (b.weights negative).2)

abbrev Constraint (n : Nat) := Expr n × Expr n

def row (signs : Fin n → Bool) (eq : Constraint n) : ACBasis.Row n :=
  let l := eq.1.weights signs
  let r := eq.2.weights signs
  .ofWeights (add l.1 r.2) (add r.1 l.2)

def profiles : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => [false,true].flatMap fun b => (profiles n).map fun tail => Fin.cases b tail

def signed (negative : Fin n → Bool) (x : Vec n) (i : Fin n) : Int :=
  if negative i then -(x i : Int) else (x i : Int)

abbrev Column (basis : (Fin n → Bool) → List (Vec n)) :=
  (d : Fin n → Bool) × Fin (basis d).length

def columns (basis : (Fin n → Bool) → List (Vec n)) : List (Column basis) :=
  (profiles n).flatMap fun d => (List.finRange (basis d).length).map fun j => ⟨d,j⟩

local instance : DecidableEq (Fin n → Bool) := fun a b =>
  decidable_of_iff (∀ i, a i = b i) ⟨funext,congrFun⟩

/-- One coordinate of a symbolic answer, split into its two signs.
Repeated occurrences of a column refer to the same witness in every coordinate. -/
def slots (basis : (Fin n → Bool) → List (Vec n)) (active : List (Column basis))
    (i : Fin n) (negative : Bool) : List (Column basis) :=
  (profiles n).flatMap fun d =>
    if d i = negative then (List.finRange (basis d).length).flatMap fun j =>
      if (⟨d,j⟩ : Column basis) ∈ active then List.replicate ((basis d).get j i) (⟨d,j⟩ : Column basis) else []
    else []

def graphBasis (graph : List (Expr n × Fin n)) (d : Fin n → Bool) : List (Vec n) :=
  generate (graph.map fun p => row d (p.1,.input p.2))

end TamarinAlgebra.Rewriting.DHPeer.SignedMatrix

