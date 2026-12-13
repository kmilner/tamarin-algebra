import TamarinAlgebra.Api
import TamarinAlgebra.Spec.Wire.VariantDecision

/- Run from lean/ with lake env lean ../audit/Checks.lean.
   Regression checks for the audit findings. -/
open TamarinAlgebra Api
namespace Audit

-- The table has only row 0, yet the RHS names row 1.
-- The observation is always A. The unused first query row varies.
def path (first : UInt64) :=
  Executable.theoryPathReduce never 0 #[0,0,0] 0 #[#[2,16]] #[0,1] #[#[2,first],#[2,16]] 1 8
#guard path 17 == #[#[0]]
#guard path 18 == #[#[0]]
#guard Executable.theoryReduce never 0 #[0,0,0] 0 #[#[2,16]] #[0,1] #[#[2,17],#[2,16]] 1 8 == #[#[0]]

-- All three decoders must reject the malformed table.
def malformedTable : TamarinAlgebra.Theory.Table :=
  ⟨⟨false,false,false,false,false,#[0,0,0],0⟩, #[#[2,16]], #[0,1]⟩

example : malformedTable.input.isSome = false ∧
    (malformedTable.pathInput #[#[2,17],#[2,16]] 1).isSome = false ∧
    (malformedTable.reduceInput #[#[2,17],#[2,16]] 1).isSome = false := by
  decide +kernel

-- A valid table with a local RHS does not depend on the unused row.
#guard [17,18].all fun first =>
  Executable.theoryPathReduce never 0 #[0,0,0] 0 #[#[2,16],#[2,17]] #[0,1]
    #[#[2,first],#[2,16]] 1 8 == #[#[1], #[2,17,0]]

def k (i : Nat) : Api.Term := .app (.user i) []
def base : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false, free := #[0,0,0], ac := 0 }
  rules := []
-- Compare the rejected fork with its certified one-rule restriction.
def single : Api.Theory := { base with rules := [(k 0,k 1)] }
#guard certify single 100 == .accepted
#guard variantsCheck single [k 0] [[]] 10 == .answer [⟨[], [k 1]⟩]
def fork : Api.Theory := { base with rules := [(k 0,k 1),(k 0,k 2)] }
#guard certify fork 100 == .rejected
#guard reduce fork (k 0) 10 == .answer (k 1)
#guard variantsCheck fork [k 0] [[]] 10 == .gaveUp
#guard variants fork [k 0] 10 == .gaveUp
#guard variantsCheck { fork with rules := fork.rules.reverse } [k 0] [[]] 10 == .gaveUp

-- The refuter positively disproves canonicality of the fork. Only use the
-- low-level checker as evidence on the certified one-rule restriction.
def nodes : Array (Array UInt64) := #[#[2,16],#[2,17],#[2,18]]
#guard Executable.theoryRefute 0 #[0,0,0] 0 nodes #[0,1,0,2] 10
#guard Executable.theoryCertify 0 #[0,0,0] 0 nodes #[0,1] 10 == .accepted
#guard Executable.theoryVariantCheck never 0 #[0,0,0] 0 nodes #[0,1]
  #[#[2,16]] #[0] #[#[]] 10 0 == #[#[1]]

-- Verify sort and agreement constraints, including raw identifier collisions.
def x : Api.Term := .var 0 .msg
def n : Api.Term := .var 0 .node
#guard matchTerms base [(x,n)] [⟨0,.msg⟩] == .answer []
#guard matchTerms base [(x,x),(n,n)] [⟨0,.msg⟩] == .gaveUp
#guard unify base [(x,k 0),(x,k 1)] == .answer []
#guard !base.equalModB (.var (2^64) .msg) (.var (2^64) .msg)
#guard base.equalModBChecked (.var (2^64) .msg) (.var (2^64) .msg) == .gaveUp
#guard base.equalModBChecked (k 0) (k 1) == .answer false
#guard base.equalModBChecked (k 0) (k 0) == .answer true
#guard base.equalModBChecked (k 3) (k 3) == .malformed
def lastVar : Api.Term := .var (2^64-1) .msg
#guard unify base [(lastVar, lastVar)] == .answer [[(⟨2^64-1, .msg⟩, lastVar)]]

-- Every sufficient word-sized depth works, including the exact bound.
open Rewriting MaudeOperations VariantCertificate in
example {s : Signature} {rules : Problem s} {q : List (TamarinAlgebra.Term s)}
    {family : List (Substitution s)} {reply : UInt64 → UInt64 → Array (Array UInt64)}
    (d : VariantCheckWire.Decision rules q family reply)
    (bound : ReferenceReduction.Bound rules) (can : CanonicalPresentation (ruleRoot rules))
    (fuel : UInt64) (deep : ∀ t, Demand (ruleRoot rules) q family t →
      CheckedReduction.Within rules fuel.toNat t) (closed : Closed (ruleRoot rules) q family) :
    reply fuel 0 = #[#[1]] :=
  (d.accepts bound can fuel deep).2 closed

end Audit
