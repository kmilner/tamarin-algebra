import TamarinAlgebra.Variants.Check.CheckedVariants
import TamarinAlgebra.Rewrite.NormalAlgebra

/-! A closed singleton variant frontier checks an entire open left side in
the supplied table. Its uniqueness proof covers steps inside the pattern and
at its root under the same normalized substitution. Constructing this frontier
requires neither global confluence nor a finite variant property assumption. -/
namespace TamarinAlgebra.DefinedPatterns
open Rewriting
variable {s : Signature} {rs : Problem s} {r : Equation s}

theorem unique_of_reply {rows} (h : CheckedVariants.Reply (ruleRoot rs) [r.lhs] rows) :
    NormalAlgebra.UniqueRow rs r := by
  intro σ norm a b left right
  exact (h.unique σ norm [a] [b] ⟨left,trivial⟩ ⟨right,trivial⟩).1

/-- A certified family of variants of the left side of `r`, in the work
counter, with the reductions of the rules bounded by the depth
`SymbolWeight.depth w` gives them (`CheckedVariants.solve`). -/
def frontier [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
    (rs : Problem s) (w : Head s → Nat) (r : Equation s) :
    Work (Option {rows // CheckedVariants.Reply (ruleRoot rs) [r.lhs] rows}) :=
  CheckedVariants.solve rs w [r.lhs]

end TamarinAlgebra.DefinedPatterns
