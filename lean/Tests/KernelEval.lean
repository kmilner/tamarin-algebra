import TamarinAlgebra.Api
import TamarinAlgebra.Api.Kernel
import Lean

/-! # The typed API in the kernel

`Api.unify`, `Api.matchTerms`, `Api.reduce`, `Api.certify`, `Api.Theory.equalModB`
and the symbol lists of a theory (`Api.Theory.freeSymbols`, …) are evaluated by
the kernel: each example below is closed by `decide +kernel`, which asks the
kernel to reduce the decision of the equation to `true`, with no compiled code
and no `native_decide` axiom. Run with `lake env lean Tests/KernelEval.lean`
after `lake build TamarinAlgebra.Api`.

The last blocks run the variant check of the exports
(`Executable.theoryVariantCheck`) in the kernel on a family that the variant
generator proposed, on words and through `Api.variantsCheck`: the generator
itself (`Api.variants`) does not reduce in the kernel, so its reply is written
out as data.

The kernel evaluates the logical definitions. Compiled code runs, where a
definition has one, its `@[csimp]` replacement, proved equal to it, so both
compute the same values. The kernel's time grows with the number of unifiers:
the twenty-five of `x + y + z = u + v` take it about 6 s (see "The typed API" in
`README.md`).

The last block scans what the kernel would have to unfold from these functions
for opaque constants and `WellFounded.fix`, the two obstacles met so far. It is a
regression guard that names the culprit when an example stops reducing, not a
proof that every call reduces: the `decide +kernel` examples are the evidence. -/

open TamarinAlgebra Api

namespace KernelEval

def theory (dh xor bp : Bool) (free : Array UInt64) (ac : UInt64)
    (rules : List (Api.Term × Api.Term) := []) : Api.Theory :=
  ⟨{ dh, xor, bp, mset := false, nat := false, free, ac }, rules⟩

/-- Two user symbols, of arities 2 and 1. -/
def free : Api.Theory := theory false false false #[2, 1] 0
/-- Bilinear pairing, with its commutative `em`. -/
def bilinear : Api.Theory := theory true false true #[2, 1] 0
/-- One user AC symbol `+`. -/
def acPlus : Api.Theory := theory false false false #[2] 1
def xorT : Api.Theory := theory false true false #[2] 0
def dhT : Api.Theory := theory true false false #[2] 0

/-- Variable `i` of sort `msg`, name `i` of sort `pub`. -/
def v (i : Nat) : Api.Term := .var i .msg
def n (i : Nat) : Api.Term := .name i .pub
def x := v 0
def y := v 1
def z := v 2
def w := v 3
def a := n 0
def b := n 1
def pair (s t : Api.Term) : Api.Term := .app (.user 0) [s, t]
def fst (s : Api.Term) : Api.Term := .app (.user 1) [s]
def snd (s : Api.Term) : Api.Term := .app (.user 2) [s]
def senc (s t : Api.Term) : Api.Term := .app (.user 3) [s, t]
def sdec (s t : Api.Term) : Api.Term := .app (.user 4) [s, t]
def plus (s t : Api.Term) : Api.Term := .app (.userAC 0) [s, t]
def em (s t : Api.Term) : Api.Term := .app .em [s, t]
def xr (s t : Api.Term) : Api.Term := .app .xor [s, t]
def exp (s t : Api.Term) : Api.Term := .app .exp [s, t]
def mult (s t : Api.Term) : Api.Term := .app .mult [s, t]

/-- Pairing with its projections and symmetric encryption:
`fst(⟨x, y⟩) → x`, `snd(⟨x, y⟩) → y`, `sdec(senc(x, k), k) → x`. -/
def pairSenc : Api.Theory :=
  theory false false false #[2, 1, 1, 2, 2] 0
    [(fst (pair x y), x), (snd (pair x y), y), (sdec (senc x y) y, x)]

/-! ## Unification -/

example : unify free [(pair x y, pair a x)] = .answer [[(⟨0, .msg⟩, a), (⟨1, .msg⟩, a)]] := by
  decide +kernel

example : unify bilinear [(em x y, em a b)] =
    .answer [[(⟨0, .msg⟩, a), (⟨1, .msg⟩, b)], [(⟨0, .msg⟩, b), (⟨1, .msg⟩, a)]] := by
  decide +kernel

/-- `x + y = a + z`: four unifiers. -/
example : unify acPlus [(plus x y, plus a z)] = .answer
    [[(⟨0, .msg⟩, a), (⟨1, .msg⟩, v 3), (⟨2, .msg⟩, v 3)],
     [(⟨0, .msg⟩, plus (v 3) a), (⟨1, .msg⟩, v 4), (⟨2, .msg⟩, plus (v 4) (v 3))],
     [(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, a), (⟨2, .msg⟩, v 3)],
     [(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, plus (v 4) a), (⟨2, .msg⟩, plus (v 4) (v 3))]] := by
  decide +kernel

/-- `x + y = z + w`: seven unifiers. -/
example : unify acPlus [(plus x y, plus z w)] = .answer
    [[(⟨0, .msg⟩, v 4), (⟨1, .msg⟩, v 5), (⟨2, .msg⟩, v 5), (⟨3, .msg⟩, v 4)],
     [(⟨0, .msg⟩, plus (v 4) (v 5)), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, plus (v 6) (v 5)), (⟨3, .msg⟩, v 4)],
     [(⟨0, .msg⟩, v 4), (⟨1, .msg⟩, v 5), (⟨2, .msg⟩, v 4), (⟨3, .msg⟩, v 5)],
     [(⟨0, .msg⟩, plus (v 4) (v 5)), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 5), (⟨3, .msg⟩, plus (v 6) (v 4))],
     [(⟨0, .msg⟩, v 4), (⟨1, .msg⟩, plus (v 5) (v 6)), (⟨2, .msg⟩, plus (v 6) (v 4)), (⟨3, .msg⟩, v 5)],
     [(⟨0, .msg⟩, v 4), (⟨1, .msg⟩, plus (v 5) (v 6)), (⟨2, .msg⟩, v 6), (⟨3, .msg⟩, plus (v 5) (v 4))],
     [(⟨0, .msg⟩, plus (v 4) (v 5)), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, plus (v 7) (v 5)),
      (⟨3, .msg⟩, plus (v 6) (v 4))]] := by
  decide +kernel

/-- `x + y + z = u + v`: twenty-five unifiers. -/
example : unify acPlus [(plus x (plus y z), plus w (v 4))] = .answer
    [[(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, plus (v 7) (v 6)),
      (⟨4, .msg⟩, v 5)],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 8) (plus (v 7) (v 6))), (⟨4, .msg⟩, v 5)],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, plus (v 7) (v 5)),
      (⟨4, .msg⟩, v 6)],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, v 7),
      (⟨4, .msg⟩, plus (v 6) (v 5))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 8) (v 6)), (⟨4, .msg⟩, plus (v 7) (v 5))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 8) (plus (v 7) (v 5))), (⟨4, .msg⟩, v 6)],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 8) (v 7)), (⟨4, .msg⟩, plus (v 6) (v 5))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, plus (v 7) (v 8)), (⟨2, .msg⟩, v 9),
      (⟨3, .msg⟩, plus (v 9) (plus (v 8) (v 6))), (⟨4, .msg⟩, plus (v 7) (v 5))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, plus (v 6) (v 5)),
      (⟨4, .msg⟩, v 7)],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, v 6),
      (⟨4, .msg⟩, plus (v 7) (v 5))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 7) (v 6)), (⟨4, .msg⟩, plus (v 8) (v 5))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, v 7), (⟨3, .msg⟩, v 5),
      (⟨4, .msg⟩, plus (v 7) (v 6))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, v 8), (⟨3, .msg⟩, v 6),
      (⟨4, .msg⟩, plus (v 8) (plus (v 7) (v 5)))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, v 8),
      (⟨3, .msg⟩, plus (v 7) (v 5)), (⟨4, .msg⟩, plus (v 8) (v 6))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, v 8), (⟨3, .msg⟩, v 7),
      (⟨4, .msg⟩, plus (v 8) (plus (v 6) (v 5)))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, plus (v 7) (v 8)), (⟨2, .msg⟩, v 9),
      (⟨3, .msg⟩, plus (v 8) (v 6)), (⟨4, .msg⟩, plus (v 9) (plus (v 7) (v 5)))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, plus (v 7) (v 8)),
      (⟨3, .msg⟩, plus (v 8) (plus (v 6) (v 5))), (⟨4, .msg⟩, v 7)],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, plus (v 7) (v 8)),
      (⟨3, .msg⟩, plus (v 8) (v 6)), (⟨4, .msg⟩, plus (v 7) (v 5))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, plus (v 8) (v 9)),
      (⟨3, .msg⟩, plus (v 9) (plus (v 7) (v 6))), (⟨4, .msg⟩, plus (v 8) (v 5))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, plus (v 7) (v 8)),
      (⟨3, .msg⟩, plus (v 8) (v 5)), (⟨4, .msg⟩, plus (v 7) (v 6))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, v 6), (⟨2, .msg⟩, plus (v 7) (v 8)), (⟨3, .msg⟩, v 8),
      (⟨4, .msg⟩, plus (v 7) (plus (v 6) (v 5)))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, v 7), (⟨2, .msg⟩, plus (v 8) (v 9)),
      (⟨3, .msg⟩, plus (v 9) (v 6)), (⟨4, .msg⟩, plus (v 8) (plus (v 7) (v 5)))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, plus (v 8) (v 9)),
      (⟨3, .msg⟩, plus (v 9) (plus (v 7) (v 5))), (⟨4, .msg⟩, plus (v 8) (v 6))],
     [(⟨0, .msg⟩, v 5), (⟨1, .msg⟩, plus (v 6) (v 7)), (⟨2, .msg⟩, plus (v 8) (v 9)),
      (⟨3, .msg⟩, plus (v 9) (v 7)), (⟨4, .msg⟩, plus (v 8) (plus (v 6) (v 5)))],
     [(⟨0, .msg⟩, plus (v 5) (v 6)), (⟨1, .msg⟩, plus (v 7) (v 8)), (⟨2, .msg⟩, plus (v 9) (v 10)),
      (⟨3, .msg⟩, plus (v 10) (plus (v 8) (v 6))), (⟨4, .msg⟩, plus (v 9) (plus (v 7) (v 5)))]] := by
  decide +kernel

/-- `x + x + y = z + z + a`, with repeated variables: the columns of equal
coefficients are merged before the feasibility test
(`ACFeasibility.ColumnQuotient.representatives`). -/
example : unify acPlus [(plus x (plus x y), plus z (plus z a))] = .answer
    [[(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, a), (⟨2, .msg⟩, v 3)],
     [(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, plus a (plus (v 4) (v 4))), (⟨2, .msg⟩, plus (v 4) (v 3))]] := by
  decide +kernel

example : unify xorT [(xr x y, xr a z)] = .answer
    [[(⟨0, .msg⟩, a), (⟨1, .msg⟩, v 3), (⟨2, .msg⟩, v 3)],
     [(⟨0, .msg⟩, xr (v 3) a), (⟨1, .msg⟩, v 4), (⟨2, .msg⟩, xr (v 4) (v 3))],
     [(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, a), (⟨2, .msg⟩, v 3)],
     [(⟨0, .msg⟩, v 3), (⟨1, .msg⟩, xr (v 4) a), (⟨2, .msg⟩, xr (v 4) (v 3))]] := by
  decide +kernel

example : unify dhT [(exp a x, exp a (mult y z))] =
    .answer [[(⟨0, .msg⟩, mult y z), (⟨1, .msg⟩, y), (⟨2, .msg⟩, z)]] := by
  decide +kernel

/-- The equations do not denote: `user 2` is not a symbol of `free`. -/
example : unify free [(.app (.user 2) [x], x)] = .malformed := by
  decide +kernel

/-! ## Matching -/

example : matchTerms free [(pair x y, pair a (pair b a))] [⟨0, .msg⟩, ⟨1, .msg⟩] =
    .answer [[(⟨0, .msg⟩, a), (⟨1, .msg⟩, pair b a)]] := by
  decide +kernel

example : matchTerms acPlus [(plus x y, plus a (plus b a))] [⟨0, .msg⟩, ⟨1, .msg⟩] = .answer
    [[(⟨0, .msg⟩, plus a b), (⟨1, .msg⟩, a)],
     [(⟨0, .msg⟩, plus a a), (⟨1, .msg⟩, b)],
     [(⟨0, .msg⟩, a), (⟨1, .msg⟩, plus b a)],
     [(⟨0, .msg⟩, b), (⟨1, .msg⟩, plus a a)]] := by
  decide +kernel

/-! ## Equality modulo B

`Theory.equalModB` asks the matcher with no variable bindable
(`Api.equalModB_iff`); the rules of the theory play no part, so `x ⊕ x` is not
equal to `zero` modulo B. The symbol lists are data. -/

example : xorT.equalModB (xr a (xr b x)) (xr (xr x a) b) = true := by
  decide +kernel

example : dhT.equalModB (mult a (mult x (exp b y))) (mult (mult (exp b y) a) x) = true := by
  decide +kernel

example : acPlus.equalModB (plus a x) (plus x b) = false := by
  decide +kernel

example : xorT.equalModB (xr x x) (.app .zero []) = false := by
  decide +kernel

example : dhT.equalModB (exp a x) (exp x a) = false := by
  decide +kernel

example : dhT.freeSymbols = [(.exp, 2), (.inv, 1), (.one, 0), (.dhNeutral, 0), (.user 0, 2)] ∧
    dhT.cSymbols = [] ∧ dhT.acSymbols = [.mult] := by
  decide +kernel

example : bilinear.cSymbols = [.em] ∧ acPlus.acSymbols = [.userAC 0] := by
  decide +kernel

/-! ## Reduction -/

example : reduce pairSenc (sdec (senc (fst (pair x y)) w) w) 100 = .answer x := by
  decide +kernel

example : reduce dhT (exp (exp a x) y) 100 = .answer (exp a (mult x y)) := by
  decide +kernel

/-! ## Certification -/

example : certify pairSenc 100 = .accepted := by decide +kernel
example : certify xorT 100 = .accepted := by decide +kernel
example : certify dhT 100 = .accepted := by decide +kernel

/-! ## The variant check

The family of variants of `fst(y)` modulo `pairSenc` (`y` itself, and
`y ↦ ⟨x₁, x₂⟩` with value `x₁`) as the generator `tamarin_theory_maude_variants`
replies it (`#[1, 6]`, six further rows, then the two members), checked by the
variant check of the exports: `#[#[1]]` accepts it. Without its second member
the family is incomplete: the check rejects it (`#[#[2, reason, index]]`), the
closure of its first member failing (reason 3). -/

def query : List Api.Term := [fst y]

def check (family : Array (Array UInt64)) : Array (Array UInt64) :=
  let e := encode pairSenc.signature query
  let more : Array (Array UInt64) := #[#[0, 1, 2], #[0, 9223372036854775808, 2], #[0, 1, 2],
    #[0, 9223372036854775808, 2], #[0, 9223372036854775809, 2], #[2, 16, 5, 6]]
  Executable.theoryVariantCheck never pairSenc.table.flags pairSenc.table.free pairSenc.table.ac
    pairSenc.table.nodes pairSenc.table.rules (e.1 ++ more) e.2 family 1000 0

example : check #[#[2, 3], #[4, 7]] = #[#[1]] := by decide +kernel
example : check #[#[2, 3]] = #[#[2, 3, 0]] := by decide +kernel

/-! ## Checking a family of typed variants

`Api.variantsCheck` is how a proof uses variants without compiled code: the
family is computed outside the kernel, here by `#eval Api.variants …` (each row's
`subst`, pasted), and checked in the kernel. Its answer lists the members with
their values; `Api.variantsCheck_correct` says what it means. -/

/-- `2^63`, the first identifier of a variable a variant introduces. -/
def r (i : Nat) : Api.Term := v (9223372036854775808 + i)

/-- `#eval variants pairSenc [fst y] 1000`, the substitutions of its rows. -/
def fstFamily : List Subst := [[(⟨1, .msg⟩, r 0)], [(⟨1, .msg⟩, pair (r 0) (r 1))]]

example : variantsCheck pairSenc [fst y] fstFamily 1000 = .answer
    [⟨[(⟨1, .msg⟩, r 0)], [fst (r 0)]⟩, ⟨[(⟨1, .msg⟩, pair (r 0) (r 1))], [r 0]⟩] := by
  decide +kernel

/-- The identity variant written as `[]`: its row reads `y ↦ y`. -/
example : variantsCheck pairSenc [fst y] [[], [(⟨1, .msg⟩, pair x z)]] 1000 = .answer
    [⟨[(⟨1, .msg⟩, y)], [fst y]⟩, ⟨[(⟨1, .msg⟩, pair x z)], [x]⟩] := by
  decide +kernel

/-- Without its second member the family is incomplete: the check rejects it. -/
example : variantsCheck pairSenc [fst y] [[(⟨1, .msg⟩, r 0)]] 1000 = .gaveUp := by decide +kernel

/-- A member that is not a variant: `⟨fst(⟨x, w⟩), z⟩` is not normal. -/
example : variantsCheck pairSenc [fst y] [[], [(⟨1, .msg⟩, pair x z)], [(⟨1, .msg⟩, pair (fst (pair x w)) z)]] 1000 =
    .gaveUp := by
  decide +kernel

/-- Diffie–Hellman: `#eval variants dhT [exp a x] 1000`. -/
example : variantsCheck dhT [exp a x] [[(⟨0, .msg⟩, r 0)], [(⟨0, .msg⟩, .app .one [])]] 1000 = .answer
    [⟨[(⟨0, .msg⟩, r 0)], [exp a (r 0)]⟩, ⟨[(⟨0, .msg⟩, .app .one [])], [a]⟩] := by
  decide +kernel

/-- Exclusive or: `#eval variants xorT [x ⊕ a] 1000`. -/
example : variantsCheck xorT [xr x a]
    [[(⟨0, .msg⟩, r 0)], [(⟨0, .msg⟩, a)], [(⟨0, .msg⟩, xr (r 0) a)], [(⟨0, .msg⟩, .app .zero [])]] 1000 =
    .answer [⟨[(⟨0, .msg⟩, r 0)], [xr (r 0) a]⟩, ⟨[(⟨0, .msg⟩, a)], [.app .zero []]⟩,
      ⟨[(⟨0, .msg⟩, xr (r 0) a)], [r 0]⟩, ⟨[(⟨0, .msg⟩, .app .zero [])], [a]⟩] := by
  decide +kernel

/-- The terms of a protocol rule that decrypts a message `m` with a key `k`
and projects the plaintext, and sends a pair, with their six variants
(`#eval variants pairSenc rule 1000`). The kernel takes about 6 s. -/
def m := v 4
def k := v 5
def rule : List Api.Term := [sdec m k, fst (sdec m k), snd (sdec m k), pair x (fst y)]
def ruleFamily : List Subst :=
  [[(⟨4, .msg⟩, r 0), (⟨5, .msg⟩, r 1), (⟨0, .msg⟩, r 2), (⟨1, .msg⟩, r 3)],
   [(⟨4, .msg⟩, senc (r 0) (r 1)), (⟨5, .msg⟩, r 1), (⟨0, .msg⟩, r 2), (⟨1, .msg⟩, r 3)],
   [(⟨4, .msg⟩, r 2), (⟨5, .msg⟩, r 3), (⟨0, .msg⟩, r 4), (⟨1, .msg⟩, pair (r 0) (r 1))],
   [(⟨4, .msg⟩, senc (pair (r 0) (r 1)) (r 4)), (⟨5, .msg⟩, r 4), (⟨0, .msg⟩, r 2), (⟨1, .msg⟩, r 3)],
   [(⟨4, .msg⟩, senc (r 2) (r 4)), (⟨5, .msg⟩, r 4), (⟨0, .msg⟩, r 3), (⟨1, .msg⟩, pair (r 0) (r 1))],
   [(⟨4, .msg⟩, senc (pair (r 2) (r 3)) (r 5)), (⟨5, .msg⟩, r 5), (⟨0, .msg⟩, r 4),
    (⟨1, .msg⟩, pair (r 0) (r 1))]]

example : (variantsCheck pairSenc rule ruleFamily 1000 matches .answer _) = true := by decide +kernel

/-- The same checks through `variantsCheckK`, which computes the reply of
`variantsCheck` (`variantsCheckK_eq`) in less time and memory in the kernel:
the goal is stated with `variantsCheckK`, closed by `decide +kernel` and
rewritten. -/
example : variantsCheck dhT [exp a x] [[(⟨0, .msg⟩, r 0)], [(⟨0, .msg⟩, .app .one [])]] 1000 = .answer
    [⟨[(⟨0, .msg⟩, r 0)], [exp a (r 0)]⟩, ⟨[(⟨0, .msg⟩, .app .one [])], [a]⟩] := by
  rw [← variantsCheckK_eq]
  decide +kernel

example : (variantsCheckK pairSenc rule ruleFamily 1000 matches .answer _) = true := by decide +kernel

example : variantsCheckK pairSenc [fst y] [[(⟨1, .msg⟩, r 0)]] 1000 = .gaveUp := by decide +kernel

/-- An image that does not denote: `user 7` is not a symbol of `pairSenc`. -/
example : variantsCheck pairSenc [fst y] [[(⟨1, .msg⟩, .app (.user 7) [])]] 1000 = .malformed := by
  decide +kernel

/-! ### Edge cases of `Api.variantsCheck` -/

/-- Two bindings of one variable: the first is the image and the second is
ignored, in either order. -/
example : variantsCheck pairSenc [fst y] [[], [(⟨1, .msg⟩, pair x z), (⟨1, .msg⟩, a)]] 1000 = .answer
    [⟨[(⟨1, .msg⟩, y)], [fst y]⟩, ⟨[(⟨1, .msg⟩, pair x z)], [x]⟩] := by
  decide +kernel

example : variantsCheck pairSenc [fst y] [[(⟨1, .msg⟩, y), (⟨1, .msg⟩, pair x z)], [(⟨1, .msg⟩, pair x z)]] 1000 =
    .answer [⟨[(⟨1, .msg⟩, y)], [fst y]⟩, ⟨[(⟨1, .msg⟩, pair x z)], [x]⟩] := by
  decide +kernel

/-- An image of the wrong sort: a `fresh` variable bound to a pair. The family
is complete without that member. -/
example : variantsCheck pairSenc [fst (.var 1 .fresh)] [[]] 1000 =
    .answer [⟨[(⟨1, .fresh⟩, .var 1 .fresh)], [fst (.var 1 .fresh)]⟩] := by
  decide +kernel

example : variantsCheck pairSenc [fst (.var 1 .fresh)] [[], [(⟨1, .fresh⟩, pair x z)]] 1000 = .gaveUp := by
  decide +kernel

/-- The same for a variable outside the query: its binding is checked too. -/
example : variantsCheck pairSenc [fst y] [[(⟨7, .fresh⟩, pair x z)], [(⟨1, .msg⟩, pair x z)]] 1000 = .gaveUp := by
  decide +kernel

/-- No fuel: the check cannot normalize anything. -/
example : variantsCheck pairSenc [fst y] [[], [(⟨1, .msg⟩, pair x z)]] 0 = .gaveUp := by
  decide +kernel

/-- An empty family covers nothing, not even for an empty query. -/
example : variantsCheck pairSenc [fst y] [] 1000 = .gaveUp := by decide +kernel
example : variantsCheck pairSenc [x] [] 1000 = .gaveUp := by decide +kernel
example : variantsCheck pairSenc [] [] 1000 = .gaveUp := by decide +kernel

/-- An empty query: the identity is its one variant, with no bindings and no values. -/
example : variantsCheck pairSenc [] [[]] 1000 = .answer [⟨[], []⟩] := by decide +kernel

/-- An image that uses a variable of the query (`y ↦ ⟨x, z⟩` in `⟨fst(y), x⟩`)
ties the two: the member covers no instance with `y ↦ ⟨u, z⟩` and `u ≠ x`, so
the family is incomplete. With a variable outside the query it is complete. -/
example : variantsCheck pairSenc [pair (fst y) x] [[], [(⟨1, .msg⟩, pair x z)]] 1000 = .gaveUp := by
  decide +kernel

example : variantsCheck pairSenc [pair (fst y) x] [[], [(⟨1, .msg⟩, pair w z)]] 1000 = .answer
    [⟨[(⟨1, .msg⟩, y), (⟨0, .msg⟩, x)], [pair (fst y) x]⟩,
     ⟨[(⟨1, .msg⟩, pair w z), (⟨0, .msg⟩, x)], [pair w x]⟩] := by
  decide +kernel


/-! ## What the kernel cannot unfold

Every definition reachable from the values of `Api.unify`, `Api.matchTerms`,
`Api.reduce`, `Api.certify`, the variant check, `Api.variantsCheck`, `Api.variantsCheckK`,
`Api.Theory.equalModB` and the symbol lists, followed through the values
of definitions, is something the kernel can unfold: no opaque constant (a
`partial` definition, `mixHash`, `System.Platform.getNumBits` behind the hash
maps and sets of `Std`) and no well-founded recursion through `WellFounded.fix`,
whose proof Lean 4.36 hides behind `Lean.opaqueId` for every measure other than
one natural number (`List.merge`, `List.mergeSort`, recursion with the default
measure). A compiled replacement (`@[csimp]`) may use any of them. Two kinds of
constant are not followed: the messages of `panic`, which the kernel never
builds, and `VariantCertificate.codes`, whose hashes the logical variant check
stores in its index but never reads (`VariantCertificate.allJoined`). -/

open Lean in
run_cmd do
  let env ← getEnv
  let roots := [``Api.unify, ``Api.matchTerms, ``Api.reduce, ``Api.certify,
    ``Executable.theoryVariantCheck, ``Api.variantsCheck, ``Api.variantsCheckK, ``Api.Theory.equalModB,
    ``Api.Theory.freeSymbols, ``Api.Theory.cSymbols, ``Api.Theory.acSymbols]
  let unread := [``panicWithPosWithDecl, ``panicWithPos, ``mkPanicMessage,
    ``mkPanicMessageWithDecl, ``VariantCertificate.codes]
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut found : Array String := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || unread.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | some (.opaqueInfo _) => found := found.push s!"{c} is opaque"
    | some (.defnInfo d) =>
      let used := d.value.getUsedConstants
      if used.contains ``WellFounded.fix then
        found := found.push s!"{c} recurses through WellFounded.fix"
      todo := used.toList ++ todo
    | _ => pure ()
  unless found.isEmpty do
    throwError "definitions the kernel cannot unfold, reachable from the typed API:\n{"\n".intercalate found.toList}"
  logInfo m!"{seen.size} constants reachable from the typed API, all unfolded by the kernel"

end KernelEval
