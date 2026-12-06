import TamarinAlgebra.Api.Report

/-! # The typed API by example

`TamarinAlgebra.Api` takes terms written as Lean values and returns answers as
Lean values. Each `#guard` below checks one answer; the theorems that say what
the answers mean are `Api.unify_correct`, `Api.matchTerms_correct`,
`Api.certify_sound`, `Api.reduce_correct` and `Api.variants_correct` in
`TamarinAlgebra/Contract.lean`. Run with `lake env lean Tests/ApiExample.lean`
after `lake build TamarinAlgebra.Api`.

The first block is the example of the top-level README: Diffie–Hellman with
one user function `h`; the unifier of `h(x) = h(h(y))`, the match of `g^x` on
`g^h(y)` binding `x` only, the certificate of the theory, the normal form
`g^(x*y)` of `(g^x)^y`, and the two variants of `g^x` (`x` itself, and
`x ↦ one` with the value `g`; a variable a variant introduces has an
identifier from `2^63`). -/

open TamarinAlgebra Api

namespace ApiExample

/-- Diffie–Hellman, with one user function `h` of arity 1: user symbol 0. -/
def dh : Api.Theory where
  signature := { dh := true, xor := false, bp := false, mset := false, nat := false, free := #[1], ac := 0 }
  rules := []

def x : Api.Term := .var 0 .msg
def y : Api.Term := .var 1 .msg
def g : Api.Term := .name 0 .pub
def h (t : Api.Term) : Api.Term := .app (.user 0) [t]
def exp (a b : Api.Term) : Api.Term := .app .exp [a, b]
def mult (a b : Api.Term) : Api.Term := .app .mult [a, b]

#guard unify dh [(h x, h (h y))] == .answer [[(⟨0, .msg⟩, h y), (⟨1, .msg⟩, y)]]
#guard matchTerms dh [(exp g x, exp g (h y))] [⟨0, .msg⟩] == .answer [[(⟨0, .msg⟩, h y), (⟨1, .msg⟩, y)]]
#guard certify dh 100 == .accepted
#guard reduce dh (exp (exp g x) y) 100 == .answer (exp g (mult x y))
#guard variants dh [exp g x] 1000 == .answer [
  ⟨[(⟨0, .msg⟩, .var (2 ^ 63) .msg)], [exp g (.var (2 ^ 63) .msg)]⟩,
  ⟨[(⟨0, .msg⟩, .app .one [])], [g]⟩]

/-! ## More unification -/

-- `h(x) = g` has no unifier: the empty family proves it (`Api.unify_empty`).
#guard unify dh [(h x, g)] == .answer []

-- Modulo the AC product, `x * h(y) = h(g) * g` has the unifier `x ↦ g, y ↦ g`.
#eval unify dh [(mult x (h y), mult (h g) g)]
#guard unify dh [(mult x (h y), mult (h g) g)] == .answer [[(⟨0, .msg⟩, g), (⟨1, .msg⟩, g)]]

-- A symbol the theory does not declare does not denote.
#guard unify dh [(.app (.user 1) [x], x)] == .malformed

/-! ## Exclusive or, and a user rule -/

/-- Exclusive or, and pairing as two user functions with the rule `fst(pair(x, y)) → x`. -/
def xorPair : Api.Theory where
  signature := { dh := false, xor := true, bp := false, mset := false, nat := false, free := #[2, 1], ac := 0 }
  rules := [(.app (.user 1) [.app (.user 0) [x, y]], x)]

def xor (a b : Api.Term) : Api.Term := .app .xor [a, b]
def pair (a b : Api.Term) : Api.Term := .app (.user 0) [a, b]
def fst (a : Api.Term) : Api.Term := .app (.user 1) [a]

#guard certify xorPair 100 == .accepted

#guard reduce xorPair (xor (xor x g) x) 100 == .answer g
#guard reduce xorPair (fst (pair (xor g g) y)) 100 == .answer (.app .zero [])

-- `x ⊕ g` has four variants: `x` itself, `x ↦ g` (value zero),
-- `x ↦ z ⊕ g` (value `z`) and `x ↦ zero` (value `g`).
#eval variants xorPair [xor x g] 1000
#guard (match variants xorPair [xor x g] 1000 with
  | .answer rows => rows.length == 4
  | _ => false)

-- A rule may not contain a name, so this theory does not denote.
#guard certify { xorPair with rules := [(fst g, g)] } 100 == .rejected
#guard reduce { xorPair with rules := [(fst g, g)] } x 100 == .malformed

/-! ## Why `certify` refuses

`certify` replies `.accepted`, `.rejected` or `.outOfBudget`. Acceptance holds
at every larger budget (`Api.certify_mono`); a rejection holds at every larger
budget and no budget accepts (`Api.certify_rejected`,
`Api.certify_rejected_mono`); `.outOfBudget` claims nothing: the work counter
the budget gives the row check ran out, and a larger budget may help. These
theorems are in the contract.

`certifyReport` gives the same verdict (`Api.certifyReport_verdict`) with the
first check that failed and the index of the user rule it failed on. An
`.outOfBudget` report also carries an optional hint, what the refuter finds
when it finds something; it is a diagnosis only. Its theorems are in
`TamarinAlgebra/Api/Report.lean`. -/

#guard certifyReport dh 100 == .accepted
#guard certifyReport xorPair 100 == .accepted

-- The rule `fst(g) → g` contains a name: user rule 0 does not denote.
#guard certifyReport { xorPair with rules := [(fst g, g)] } 100 == .malformed (some 0)

-- An identifier that does not fit in a word.
#guard certifyReport { xorPair with rules := [(fst (.var (2 ^ 64) .msg), .var (2 ^ 64) .msg)] } 100 == .tooLarge

-- `h(x) → y` is not range restricted. The builtin DH rules come first in the
-- table, but the index is that of the user rule.
#guard certifyReport { dh with rules := [(h x, y)] } 100 == .rejected .variables (some 0)

-- `h(x) → h(x)` does not terminate: no weight decreases along it.
#guard certifyReport { dh with rules := [(h x, h x)] } 100 == .rejected .weight (some 0)

/-- The trapdoor commitment of regression/diff/issue223 with pairing as user
rules: `commit` 0/3, `fake` 1/4, `fst` 2/1, `open` 3/3, `pair` 4/2, `pk` 5/1,
`snd` 6/1. The left sides nest defined symbols, so the certifier searches for
the variants of each, which the work of a budget of 16 does not cover. -/
def trapdoor : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false,
                 free := #[3, 4, 1, 3, 2, 1, 1], ac := 0 }
  rules :=
    let v (i : Nat) : Api.Term := .var i .msg
    let f (i : Nat) (args : List Api.Term) : Api.Term := .app (.user i) args
    [(f 0 [v 0, f 1 [v 1, v 2, v 3, v 0], f 5 [v 3]], f 0 [v 1, v 2, f 5 [v 3]]),
     (f 1 [v 0, f 1 [v 1, v 2, v 3, v 0], v 3, v 4], f 1 [v 1, v 2, v 3, v 4]),
     (f 2 [f 4 [v 5, v 6]], v 5),
     (f 3 [f 0 [v 7, v 2, f 5 [v 3]], v 2, v 3], v 7),
     (f 3 [f 0 [v 1, v 2, f 5 [v 3]], f 1 [v 1, v 2, v 3, v 0], v 3], v 0),
     (f 6 [f 4 [v 5, v 6]], v 6)]

#guard certifyReport trapdoor 16 == .outOfBudget .rowCheck (some 4) none
#guard certifyReport trapdoor 21 == .accepted
#guard certifyReport trapdoor 64 == .accepted
#guard certify trapdoor 16 == .outOfBudget
#guard certify trapdoor 21 == .accepted

/-- `f(x) → c` and `f(a) → b`, with `f` 0/1 and constants `a` 1, `b` 2, `c` 3:
`f(a)` has the two normal forms `b` and `c`. -/
def overlap : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false,
                 free := #[1, 0, 0, 0], ac := 0 }
  rules := [(.app (.user 0) [x], .app (.user 3) []), (.app (.user 0) [.app (.user 1) []], .app (.user 2) [])]

-- The refuter, run with the same budget, finds the two normal forms of the
-- left side of rule 1, which no budget certifies. With a budget of 1 it finds
-- nothing; the row check of rule 0 ends with `false` anyway: the variants of
-- its left side give two different irreducible values on `x ↦ a`. With no
-- budget the row check has no work to spend.
#guard certifyReport overlap 100 == .rejected .confluence (some 1)
#guard certifyReport overlap 1 == .rejected .rowCheck (some 0)
#guard certifyReport overlap 0 == .outOfBudget .rowCheck (some 0) none
-- The refuter changes which check a report names, never the verdict.
#guard certify overlap 100 == .rejected
#guard certify overlap 1 == .rejected
#guard certify overlap 0 == .outOfBudget

/-- `f(g(x)) → x` and `g(a) → b`, with `f` 0/1, `g` 1/1 and constants `a` 2,
`b` 3. The term `f(g(a))` has the two normal forms `a` and `f(b)`, but no left
side has two, so the refuter, which reduces left sides, finds nothing. The
variants of `f(g(x))` are `x` itself and `x ↦ a` with the value `f(b)`: the
search for them closes, and the two rows give different irreducible values on
their common instance `x ↦ a`, at every budget. -/
def instanceOverlap : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false,
                 free := #[1, 1, 0, 0], ac := 0 }
  rules := [(.app (.user 0) [.app (.user 1) [x]], x), (.app (.user 1) [.app (.user 2) []], .app (.user 3) [])]

-- With no budget the row check has no work to spend.
#guard certifyReport instanceOverlap 0 == .outOfBudget .rowCheck (some 0) none
#guard certifyReport instanceOverlap 1 == .rejected .rowCheck (some 0)
#guard certifyReport instanceOverlap 100 == .rejected .rowCheck (some 0)

/-- `f(s(x)) → f(x)`, with `f` 0/1 and `s` 1/1: terminating and confluent, but
`f(s(x))` has infinitely many variants (`f(x)`, `f(y)` with `x ↦ s(y)`, …), so
the search for them runs out of work at every budget. `.outOfBudget` says the
counter ran out, not that a larger budget certifies the theory. -/
def unbounded : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false,
                 free := #[1, 1], ac := 0 }
  rules := [(.app (.user 0) [.app (.user 1) [x]], .app (.user 0) [x])]

#guard certifyReport unbounded 2 == .outOfBudget .rowCheck (some 0) none
#guard certify unbounded 2 == .outOfBudget

/-- `unbounded` with the rules of `overlap` after it: `f(s(x)) → f(x)`,
`g(x) → c` and `g(a) → b`, with `f` 0/1, `s` 1/1, `g` 2/1 and constants `a`
3, `b` 4, `c` 5. The row check runs out on rule 0, as for `unbounded`, so the
verdict is `.outOfBudget`. -/
def unboundedOverlap : Api.Theory where
  signature := { dh := false, xor := false, bp := false, mset := false, nat := false,
                 free := #[1, 1, 1, 0, 0, 0], ac := 0 }
  rules := [(.app (.user 0) [.app (.user 1) [x]], .app (.user 0) [x]),
            (.app (.user 2) [x], .app (.user 5) []),
            (.app (.user 2) [.app (.user 3) []], .app (.user 4) [])]

-- With a budget of 100 the refuter finds the two normal forms of the left side
-- of rule 2, and the report carries that as a hint (`some (.confluence, some
-- 2)`): no budget will certify the theory (`Api.certifyReport_outOfBudget_hint`).
-- With a budget of 2 it finds nothing, and the hint is `none`. The hint never
-- changes the verdict.
#guard certifyReport unboundedOverlap 100 == .outOfBudget .rowCheck (some 0) (some (.confluence, some 2))
#guard certifyReport unboundedOverlap 2 == .outOfBudget .rowCheck (some 0) none
#guard certify unboundedOverlap 100 == .outOfBudget
#guard certify unboundedOverlap 2 == .outOfBudget

end ApiExample
