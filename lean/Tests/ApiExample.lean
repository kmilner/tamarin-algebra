import TamarinAlgebra.Api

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
#guard certify dh 100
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

#guard certify xorPair 100

#guard reduce xorPair (xor (xor x g) x) 100 == .answer g
#guard reduce xorPair (fst (pair (xor g g) y)) 100 == .answer (.app .zero [])

-- `x ⊕ g` has four variants: `x` itself, `x ↦ g` (value zero),
-- `x ↦ z ⊕ g` (value `z`) and `x ↦ zero` (value `g`).
#eval variants xorPair [xor x g] 1000
#guard (match variants xorPair [xor x g] 1000 with
  | .answer rows => rows.length == 4
  | _ => false)

-- A rule may not contain a name, so this theory does not denote.
#guard certify { xorPair with rules := [(fst g, g)] } 100 == false
#guard reduce { xorPair with rules := [(fst g, g)] } x 100 == .malformed

end ApiExample
