import Tamarin.TheoryMaudeVariants

namespace Tamarin.TheoryMaudeVariantsTests

/-! Replies of the search behind the planned contract export
`tamarin_theory_maude_variants` (`Tamarin.TheoryMaudeVariants`), under the
caller that never stops it. The family is written as the family of a call of
`tamarin_theory_variant_check`: `#[1, n]`, `n` rows that extend the call's
further rows, then one row of (variable row, image row) pairs per variant; a
variant's variable `k` has the identifier `2^63 + k`. -/

private abbrev run := @TheoryMaudeVariants.run Interrupt.never

private def fuel : UInt64 := 1048576

/-! #### Pairing (the `Tutorial` theory)

The module and ranks of the first case of `Tests/MaudeVariantsExport.lean`:
`get variants` of `list(cons(x0, cons(fst(x0), cons(fst(x0), nil))))` lists
`x0 --> #1` and `x0 --> pair(%1, %2)`. The table's user rules are the module's
three equations; the observations are the three arguments of the fact. -/

private def tutorialFree : Array UInt64 := #[2, 2, 1, 1, 2, 1, 1]

private def tutorialRanks : Array (Array UInt64) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    33554539, 33554540, 16777325, 16777326, 16777327, 33554543, 16777329],
  #[], #[],
  #[16777317, 16777316, 16777318, 16777319],
  #[119, 116, 115, 114, 117, 120],
  #[0, 4, 5, 2, 3, 54],
  #[16777320, 33554537, 106]]

private def tutorialNodes : Array (Array UInt64) := #[
  #[0, 0, 2], #[0, 0, 2], #[2, 18, 1], #[0, 0, 2], #[2, 18, 3], #[1, 0, 0],
  #[0, 0, 2], #[0, 1, 2], #[2, 21, 7], #[2, 17, 6, 8], #[0, 1, 2], #[2, 16, 9, 10], #[0, 0, 2],
  #[0, 0, 2], #[0, 1, 2], #[2, 20, 13, 14], #[2, 18, 15], #[0, 0, 2],
  #[0, 0, 2], #[0, 1, 2], #[2, 20, 18, 19], #[2, 22, 20], #[0, 1, 2]]

private def tutorialSides : Array UInt64 := #[11, 12, 16, 17, 21, 22]

#guard run 0 tutorialFree 0 tutorialNodes tutorialSides (tutorialNodes.extract 0 5) #[0, 2, 4]
    tutorialRanks fuel tutorialNodes tutorialSides == #[#[1, 6],
  #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[0, 9223372036854775808, 2],
  #[0, 9223372036854775809, 2], #[2, 20, 8, 9],
  #[5, 6], #[7, 10]]

/-! #### An AC equation without its remainder

One user AC symbol `plus` (id 16), user symbols `f` and `g` (ids 16 and 17),
the rule `plus(f(Z), a) = g(Z)` and the observation `plus(f(c), b, X)`.
Narrowing at the product finds no unifier, so Maude lists the identity
alone, but `X = a` makes a factor of the instance a redex: the family is not
complete for the rewrite relation of the table. The table fails `coherent`,
and the search gives up. With the remainder rule
`plus(f(Z), a, Y) = plus(g(Z), Y)` the table passes, and the family is
`X --> #1`, `X --> plus(#1, a)`, `X --> a`. -/

private def acRanks : Array (Array UInt64) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16777300, 16777301],
  #[], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33554500],
  #[16777317, 16777316, 16777318, 16777319],
  #[119, 116, 115, 114, 117, 120],
  #[0, 4, 5, 2, 3, 54],
  #[16777320, 33554537, 106]]

private def acQuery : Array (Array UInt64) :=
  #[#[0, 0, 2], #[1, 3, 0], #[2, 16, 1], #[1, 2, 0], #[4, 16, 2, 3, 0]]

private def bare : Array (Array UInt64) := #[#[0, 5, 2], #[2, 16, 0], #[1, 1, 0], #[4, 16, 1, 2], #[2, 17, 0]]

private def extended : Array (Array UInt64) := bare ++ #[#[0, 6, 2], #[4, 16, 1, 2, 5], #[4, 16, 4, 5]]

#guard run 0 #[1, 1] 1 bare #[3, 4] acQuery #[4] acRanks fuel bare #[3, 4] == #[#[3]]

#guard run 0 #[1, 1] 1 extended #[3, 4, 6, 7] acQuery #[4] acRanks fuel extended #[3, 4, 6, 7] == #[#[1, 8],
  #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[0, 9223372036854775808, 2], #[1, 1, 0],
  #[4, 16, 8, 9], #[0, 0, 2], #[1, 1, 0],
  #[5, 6], #[7, 10], #[11, 12]]

end Tamarin.TheoryMaudeVariantsTests
