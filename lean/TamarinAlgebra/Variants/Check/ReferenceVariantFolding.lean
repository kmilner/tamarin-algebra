import TamarinAlgebra.Match.ReferenceMatching
import TamarinAlgebra.Variants.Join.VariantJoinSubsumption

/-! Folding on Maude variant rows compares the substitution images and the
value tuple under a single matcher. Each insertion retains a representative
for every old row and for the new one. -/
namespace TamarinAlgebra.ReferenceVariantFolding
open Rewriting VariantJoin MaudeOperations
variable {s : Signature} {I A : Type}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

def subsumes (ins : List I) (outs : List A) (g t : Row s I A) : Bool :=
  let p := rowMatch ins outs g t
  !((ReferenceMatching.matcher s).run p trivial (patternVariables p)).isEmpty

theorem subsumes_iff {ins : List I} {outs : List A} (inputs : ∀ i, i ∈ ins)
    (outputs : ∀ a, a ∈ outs) (g t : Row s I A) :
    subsumes ins outs g t = true ↔ g.Subsumes t := by
  have checked := plain_match (ReferenceMatching.matcher s) (rowMatch ins outs g t) trivial
  simpa [subsumes] using (subsumes_iff_match inputs outputs g t checked).symm

def insert (ins : List I) (outs : List A) (kept : List (Row s I A)) (row : Row s I A) :=
  if kept.any (fun old => subsumes ins outs old row) then kept
  else row :: kept.filter (fun old => !subsumes ins outs row old)

def foldRows (ins : List I) (outs : List A) : List (Row s I A) → List (Row s I A)
  | [] => []
  | r :: rs => insert ins outs (foldRows ins outs rs) r

end TamarinAlgebra.ReferenceVariantFolding
