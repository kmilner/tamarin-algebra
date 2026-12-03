import TamarinAlgebra.Runtime

namespace TamarinAlgebra.TheoryMaudeVariantsTests

/-! Replies of the contract export `tamarin_theory_maude_variants`
(`Executable.theoryMaudeVariants`, `TamarinAlgebra.TheoryMaudeVariants`), called as
the C bridge calls it, with a `poll` that never says stop. The family is
written as the family of a call of `tamarin_theory_variant_check`: `#[1, n]`,
`n` rows that extend the call's further rows, then one row of (variable row,
image row) pairs per variant; a variant's variable `k` has the identifier
`2^63 + k`. `lake env lean` does not rebuild imports, so run
`lake build TamarinAlgebra.Runtime` after changing the search. -/

private abbrev kernel := Executable.theoryMaudeVariants fun _ => false

private def fuel : UInt64 := 1048576

/-! #### Pairing (the `Tutorial` theory)

A command of a captured Maude 3.5.1 session and Maude's reply:

```
get variants in MSG : list(cons(x0:Msg,cons(tamXCFUfst(x0:Msg),cons(tamXCFUfst(x0:Msg),nil)))) .

Variant 1
rewrites: 0
TOP: list(cons(#1:Msg, cons(tamXCFUfst(#1:Msg), cons(tamXCFUfst(#1:Msg), nil))))
x0:Msg --> #1:Msg

Variant 2
rewrites: 2
TOP: list(cons(tamXCFUpair(%1:Msg, %2:Msg), cons(%1:Msg, cons(%1:Msg, nil))))
x0:Msg --> tamXCFUpair(%1:Msg, %2:Msg)
```

The module's user symbols `adec aenc fst h pair pk snd` (ids 16 to 22), its
equations `adec(aenc(x0,pk(x1)),x1) = x0`, `fst(pair(x0,x1)) = x0` and
`snd(pair(x0,x1)) = x1`. The rank of an operator is its arity times `2^24`
plus its position in the module; the variable symbols come after every
operator. The table's user rules are the module's three equations; the
observations are the three arguments of the fact. -/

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

```
get variants in MSG : list(cons(x0:Msg,cons(tamxor(x0:Msg,p(1)),nil))) .

Variant 1:  x0:Msg --> #1:Msg
Variant 2:  x0:Msg --> p(1)
Variant 3:  x0:Msg --> tamxor(%1:Msg, p(1))
Variant 4:  x0:Msg --> tamXCFUzero
```

User symbols `box fst h pair snd` (ids 16 to 20). The table has the builtin
rules of exclusive or (flag 2) and the pairing equations of the module as user
rules; the module's equations are those two and the three of exclusive or as
the module writes them. -/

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

/-! #### Diffie-Hellman (`native_shared_exponent`), over two layers

```
get variants in MSG : list(cons(x0:Fresh,cons(x1:Msg,cons(tamXCFUexp(p(2),x1:Msg),
  cons(tamXCFUexp(tamXCFUexp(p(2),x1:Msg),x0:Fresh),nil))))) .

Variant 1:  x0:Fresh --> #1:Fresh  x1:Msg --> #2:Msg
Variant 2:  x0:Fresh --> %1:Fresh  x1:Msg --> tamXCFUone
Variant 3:  x0:Fresh --> %2:Fresh  x1:Msg --> tammult(%1:Msg, tamXCFUinv(%2:Fresh))
Variant 4:  x0:Fresh --> %1:Fresh  x1:Msg --> tamXCFUinv(%1:Fresh)
Variant 5:  x0:Fresh --> %3:Fresh  x1:Msg --> tammult(%1:Msg, tamXCFUinv(tammult(%2:Msg, %3:Fresh)))
Variant 6:  x0:Fresh --> %2:Fresh  x1:Msg --> tamXCFUinv(tammult(%1:Msg, %2:Fresh))
```

User symbols `fst pair snd` (ids 16 to 18). Rows 0 to 10 are Maude's command,
the fact at row 10; the observations are its four arguments (rows 0, 1, 4 and
9). The module's equations of Diffie-Hellman and pairing follow, in module
order. The table has the builtin rules of Diffie-Hellman (flag 1) and the
pairing equations as user rules; in the rows of the table and of the module
the fact is replaced by a name. The family is Maude's six bindings in Maude's
order. -/

private def dhFree : Array UInt64 := #[1, 2, 1]

private def dhRanks : Array (Array UInt64) := #[
  #[33554541, 16777327, 107, 108, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16777328, 33554545, 16777330],
  #[], #[33554542],
  #[16777317, 16777316, 16777318, 16777319],
  #[120, 117, 116, 115, 118, 121],
  #[0, 4, 5, 2, 3, 54],
  #[16777320, 33554537, 106]]

private def dhNodes : Array (Array UInt64) := #[
  #[0, 0, 1], #[0, 1, 2], #[1, 2, 0], #[0, 1, 2], #[2, 0, 2, 3], #[1, 2, 0], #[0, 1, 2], #[2, 0, 5, 6],
  #[0, 0, 1], #[2, 0, 7, 8], #[5, 0, 1, 4, 9],
  #[0, 0, 2], #[2, 2], #[2, 0, 11, 12], #[0, 0, 2],
  #[2, 3], #[0, 0, 2], #[2, 0, 15, 16], #[2, 3],
  #[0, 0, 2], #[0, 1, 2], #[2, 0, 19, 20], #[0, 2, 2], #[2, 0, 21, 22], #[0, 0, 2], #[0, 1, 2],
  #[0, 2, 2], #[4, 0, 25, 26], #[2, 0, 24, 27],
  #[0, 0, 2], #[0, 1, 2], #[2, 17, 29, 30], #[2, 16, 31], #[0, 0, 2],
  #[0, 0, 2], #[2, 1, 34], #[2, 1, 35], #[0, 0, 2],
  #[2, 2], #[2, 1, 38], #[2, 2],
  #[0, 0, 2], #[0, 1, 2], #[2, 1, 42], #[4, 0, 41, 43], #[2, 1, 44], #[0, 1, 2], #[0, 0, 2], #[2, 1, 47],
  #[4, 0, 46, 48],
  #[0, 0, 2], #[0, 1, 2], #[2, 17, 50, 51], #[2, 18, 52], #[0, 1, 2],
  #[0, 0, 2], #[0, 1, 2], #[0, 0, 2], #[2, 1, 57], #[4, 0, 55, 56, 58], #[0, 1, 2],
  #[0, 0, 2], #[0, 0, 2], #[2, 1, 62], #[4, 0, 61, 63], #[2, 2],
  #[0, 0, 2], #[2, 2], #[4, 0, 66, 67], #[0, 0, 2],
  #[0, 0, 2], #[0, 1, 2], #[0, 0, 2], #[0, 2, 2], #[4, 0, 72, 73], #[2, 1, 74], #[4, 0, 70, 71, 75],
  #[0, 1, 2], #[0, 2, 2], #[2, 1, 78], #[4, 0, 77, 79],
  #[0, 0, 2], #[0, 0, 2], #[0, 1, 2], #[4, 0, 82, 83], #[2, 1, 84], #[4, 0, 81, 85], #[0, 1, 2], #[2, 1, 87],
  #[0, 0, 2], #[0, 1, 2], #[2, 1, 90], #[0, 2, 2], #[2, 1, 92], #[4, 0, 89, 91, 93],
  #[0, 0, 2], #[0, 1, 2], #[0, 2, 2], #[4, 0, 96, 97], #[2, 1, 98], #[4, 0, 95, 99],
  #[0, 0, 2], #[2, 1, 101], #[0, 1, 2], #[2, 1, 103], #[4, 0, 102, 104],
  #[0, 0, 2], #[0, 1, 2], #[4, 0, 106, 107], #[2, 1, 108]]

/-- The left and right side of each equation of the module. -/
private def dhSides : Array UInt64 :=
  #[13, 14, 17, 18, 23, 28, 32, 33, 36, 37, 39, 40, 45, 49, 53, 54, 59, 60, 64, 65, 68, 69, 76, 80, 86, 88,
    94, 100, 105, 109]

private def dhRows : Array (Array UInt64) := dhNodes.set! 10 #[1, 0, 0]

#guard kernel 1 dhFree 0 dhRows #[32, 33, 53, 54] (dhNodes.extract 0 10) #[0, 1, 4, 9] dhRanks fuel dhRows dhSides ==
  #[#[1, 36],
    #[0, 0, 1], #[0, 9223372036854775808, 1], #[0, 1, 2], #[0, 9223372036854775809, 2], #[0, 0, 1],
    #[0, 9223372036854775808, 1], #[0, 1, 2], #[2, 2], #[0, 0, 1], #[0, 9223372036854775809, 1], #[0, 1, 2],
    #[0, 9223372036854775808, 2], #[0, 9223372036854775809, 1], #[2, 1, 22], #[4, 0, 21, 23], #[0, 0, 1],
    #[0, 9223372036854775808, 1], #[0, 1, 2], #[0, 9223372036854775808, 1], #[2, 1, 28], #[0, 0, 1],
    #[0, 9223372036854775810, 1], #[0, 1, 2], #[0, 9223372036854775808, 2], #[0, 9223372036854775809, 2],
    #[0, 9223372036854775810, 1], #[4, 0, 34, 35], #[2, 1, 36], #[4, 0, 33, 37], #[0, 0, 1],
    #[0, 9223372036854775809, 1], #[0, 1, 2], #[0, 9223372036854775808, 2], #[0, 9223372036854775809, 1],
    #[4, 0, 42, 43], #[2, 1, 44],
    #[10, 11, 12, 13], #[14, 15, 16, 17], #[18, 19, 20, 24], #[25, 26, 27, 29], #[30, 31, 32, 38],
    #[39, 40, 41, 45]]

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

end TamarinAlgebra.TheoryMaudeVariantsTests
