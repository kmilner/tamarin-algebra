import TamarinRuntime

namespace Tamarin.TheoryMaudeVariantsTests

/-! Replies of the contract export `tamarin_theory_maude_variants`
(`Executable.theoryMaudeVariants`, `Tamarin.TheoryMaudeVariants`), called as
the C bridge calls it, with a `poll` that never says stop. The family is
written as the family of a call of `tamarin_theory_variant_check`: `#[1, n]`,
`n` rows that extend the call's further rows, then one row of (variable row,
image row) pairs per variant; a variant's variable `k` has the identifier
`2^63 + k`. `lake env lean` does not rebuild imports, so run
`lake build TamarinRuntime` after changing the search. -/

private abbrev kernel := Executable.theoryMaudeVariants fun _ => false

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

#guard kernel 0 tutorialFree 0 tutorialNodes tutorialSides (tutorialNodes.extract 0 5) #[0, 2, 4]
    tutorialRanks fuel tutorialNodes tutorialSides == #[#[1, 6],
  #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[0, 9223372036854775808, 2],
  #[0, 9223372036854775809, 2], #[2, 20, 8, 9],
  #[5, 6], #[7, 10]]

/-! #### Exclusive or (`native_free_variant_context`)

The module and ranks of the second case of `Tests/MaudeVariantsExport.lean`:
`get variants` of `list(cons(x0, cons(tamxor(x0, p(1)), nil)))` lists
`x0 --> #1`, `x0 --> p(1)`, `x0 --> tamxor(%1, p(1))` and
`x0 --> tamXCFUzero`. The table has the builtin rules of exclusive or (flag 2)
and the pairing equations of the module as user rules; the module's equations
are those two and the three of exclusive or as the module writes them. -/

private def xorFree : Array UInt64 := #[2, 1, 1, 2, 1]

private def xorRanks : Array (Array UInt64) := #[
  #[0, 0, 0, 0, 107, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33554541, 16777326, 16777327, 33554544, 16777329],
  #[], #[0, 33554540],
  #[16777317, 16777316, 16777318, 16777319],
  #[119, 116, 115, 114, 117, 120],
  #[0, 4, 5, 2, 3, 54],
  #[16777320, 33554537, 106]]

/-- The rows of the module, the fact wrapper (row 4) replaced by a name. -/
private def xorNodes : Array (Array UInt64) := #[
  #[0, 0, 2], #[0, 0, 2], #[1, 1, 0], #[4, 1, 1, 2], #[1, 0, 0],
  #[0, 0, 2], #[0, 1, 2], #[2, 19, 5, 6], #[2, 17, 7], #[0, 0, 2],
  #[0, 0, 2], #[0, 1, 2], #[2, 19, 10, 11], #[2, 20, 12], #[0, 1, 2],
  #[0, 0, 2], #[0, 0, 2], #[4, 1, 15, 16], #[2, 4],
  #[0, 0, 2], #[0, 0, 2], #[0, 1, 2], #[4, 1, 19, 20, 21], #[0, 1, 2],
  #[0, 0, 2], #[2, 4], #[4, 1, 24, 25], #[0, 0, 2]]

private def xorSides : Array UInt64 := #[8, 9, 13, 14, 17, 18, 22, 23, 26, 27]

private def xorRules : Array UInt64 := #[8, 9, 13, 14]

#guard kernel 2 xorFree 0 xorNodes xorRules (xorNodes.extract 0 4) #[0, 3] xorRanks fuel xorNodes xorSides ==
  #[#[1, 10],
    #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[1, 1, 0], #[0, 0, 2],
    #[0, 9223372036854775808, 2], #[1, 1, 0], #[4, 1, 9, 10], #[0, 0, 2], #[2, 4],
    #[4, 5], #[6, 7], #[8, 11], #[12, 13]]

/-! #### An AC equation without its remainder

One user AC symbol `plus` (id 16), user symbols `f` and `g` (ids 16 and 17),
the rule `plus(f(Z), a) = g(Z)` and the observation `plus(f(c), b, X)`.
Narrowing at the product finds no unifier, so Maude lists the identity
alone, but `X = a` makes a factor of the instance a redex: the family is not
complete for the rewrite relation of the table. The table fails `coherent`,
and the export gives up for that reason (`2`). With the remainder rule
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

#guard kernel 0 #[1, 1] 1 bare #[3, 4] acQuery #[4] acRanks fuel bare #[3, 4] == #[#[3, 2]]

-- the remainder rule in the module but not in the table: not the same rules
#guard kernel 0 #[1, 1] 1 bare #[3, 4] acQuery #[4] acRanks fuel extended #[3, 4, 6, 7] == #[#[3, 3]]

#guard kernel 0 #[1, 1] 1 extended #[3, 4, 6, 7] acQuery #[4] acRanks fuel extended #[3, 4, 6, 7] == #[#[1, 8],
  #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[0, 9223372036854775808, 2], #[1, 1, 0],
  #[4, 16, 8, 9], #[0, 0, 2], #[1, 1, 0],
  #[5, 6], #[7, 10], #[11, 12]]

/-! #### An idempotence equation on an AC symbol

One user AC symbol `merge` (id 16), one user constant `red` (id 16), the rule
`merge(red, red) = red` and the observation `merge(X, red)`, as in the AC
marker fixture. A product with a third factor, `merge(red, red, Y)`, is not
an instance of a left side, so the table is not coherent and the export gives
up (`2`). With the remainder rule `merge(red, red, Y) = merge(red, Y)` it lists
`X --> #1`, `X --> red`, `X --> merge(red, #1)`. -/

private def mergeRanks : Array (Array UInt64) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100],
  #[], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33554500],
  #[16777317, 16777316, 16777318, 16777319],
  #[119, 116, 115, 114, 117, 120],
  #[0, 4, 5, 2, 3, 54],
  #[16777320, 33554537, 106]]

private def mergeQuery : Array (Array UInt64) := #[#[0, 0, 2], #[2, 16], #[4, 16, 0, 1]]

private def mergeBare : Array (Array UInt64) := #[#[2, 16], #[2, 16], #[4, 16, 0, 1], #[2, 16]]

private def mergeExtended : Array (Array UInt64) :=
  mergeBare ++ #[#[0, 0, 2], #[4, 16, 0, 1, 4], #[4, 16, 3, 4]]

#guard kernel 0 #[0] 1 mergeBare #[2, 3] mergeQuery #[2] mergeRanks fuel mergeBare #[2, 3] == #[#[3, 2]]

#guard kernel 0 #[0] 1 mergeExtended #[2, 3, 5, 6] mergeQuery #[2] mergeRanks fuel mergeExtended #[2, 3, 5, 6] ==
  #[#[1, 8],
    #[0, 0, 2], #[0, 9223372036854775808, 2], #[0, 0, 2], #[2, 16], #[0, 0, 2], #[2, 16],
    #[0, 9223372036854775808, 2], #[4, 16, 8, 9],
    #[3, 4], #[5, 6], #[7, 10]]

/-! #### Other replies

Out of fuel (the give-up reason `1`), an observation root outside the further rows (malformed),
arguments that are no signature (foreign), and a caller that says stop. -/

#guard kernel 2 xorFree 0 xorNodes xorRules (xorNodes.extract 0 4) #[0, 3] xorRanks 0 xorNodes xorSides == #[#[3, 1]]
#guard kernel 2 xorFree 0 xorNodes xorRules (xorNodes.extract 0 4) #[0, 9] xorRanks fuel xorNodes xorSides ==
  #[#[0]]
#guard kernel 32 xorFree 0 xorNodes xorRules (xorNodes.extract 0 4) #[0, 3] xorRanks fuel xorNodes xorSides ==
  #[#[0]]
#guard Executable.theoryMaudeVariants (fun _ => true) 2 xorFree 0 xorNodes xorRules (xorNodes.extract 0 4) #[0, 3]
  xorRanks fuel xorNodes xorSides == #[#[4]]

end Tamarin.TheoryMaudeVariantsTests
