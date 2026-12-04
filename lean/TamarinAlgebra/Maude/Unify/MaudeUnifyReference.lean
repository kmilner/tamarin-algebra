import TamarinAlgebra.Maude.Unify.MaudeUnifyExport
import TamarinAlgebra.Wire.TheoryWire

/-!
# The frozen reference of `tamarin_theory_maude_unify`

The contract statements of the export say that its reply is a complete family
of unifiers, for every value of the caller's ranks, and allow it to give up.
Which family, in which order and with which names is what makes the reply
Maude's, and that is fixed by the behaviour statement
`TamarinAlgebra.theoryMaudeUnify_behaviour` of the proof root: when the caller's
`poll` says go on, the export replies exactly what `Reference.run` below
computes, on every input, the give-up word included.

`Reference.run` and every definition it depends on that is not a
specification constant (the port of Maude's unification algorithm, the slot
order, the packing of the reply, here `MaudeUnifyExport.run` and what it
calls) are reference code. The standalone audit records each of them in
`BehaviourManifest.txt`, so reference code is frozen: a faster export is a new
definition next to it, proved equal to it. See "Optimising a pinned export" in
`README.md`.
-/
namespace TamarinAlgebra.MaudeUnifyExport.Reference

/-- The reply of `tamarin_theory_maude_unify` to a call whose `poll` says go
on: the port on the query of the theory, with the caller's ranks and fuel. -/
def run (flags : UInt64) (free : Array UInt64) (ac : UInt64) (ranks : Array (Array UInt64))
    (fuel : UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  @MaudeUnifyExport.run Interrupt.never (Theory.wireDeclarations flags free ac) ranks fuel nodes roots

end TamarinAlgebra.MaudeUnifyExport.Reference
