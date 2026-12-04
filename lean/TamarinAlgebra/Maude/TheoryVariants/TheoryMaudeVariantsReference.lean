import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariants

/-!
# The frozen reference of `tamarin_theory_maude_variants`

The behaviour statement `TamarinAlgebra.theoryMaudeVariants_behaviour` of the proof
root says that, when the caller's `poll` says go on, the export replies
exactly what `Reference.run` below computes, on every input: which variants,
in which order, with which names, and when (and why) it gives up.

`Reference.run` and every definition it depends on that is not a
specification constant (the generator of Maude's listings, the port of Maude's
unification, the checks and the writing of the family, here
`TheoryMaudeVariants.run` and what it calls) are reference code, recorded in
`BehaviourManifest.txt` and frozen. A faster export is a new definition next
to it, proved equal to it. See "Optimising a pinned export" in `README.md`.
-/
namespace TamarinAlgebra.TheoryMaudeVariants.Reference

/-- The reply of `tamarin_theory_maude_variants` to a call whose `poll` says
go on. -/
def run (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (ranks : Array (Array UInt64)) (fuel : UInt64) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Array (Array UInt64) :=
  @TheoryMaudeVariants.run Interrupt.never flags free ac nodes rules extra roots ranks fuel module sides

end TamarinAlgebra.TheoryMaudeVariants.Reference
