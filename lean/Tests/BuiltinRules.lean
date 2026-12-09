import TamarinAlgebra.Api

/-! # The builtin rules as data

`Api.Theory.builtinRules` lists the rules `Api.Theory.equations` puts before
the user's (`Api.equations_builtinRules`), in the library's variable numbering
and argument order; the flag marks an AC extension rule, which
`Api.Theory.statedRules` leaves out (`Api.equations_stated_canonical`). The tables are
printed below, and compared literally under `decide +kernel`, without compiled
code. Run with `lake env lean Tests/BuiltinRules.lean` after
`lake build TamarinAlgebra.Api`. -/

open TamarinAlgebra Api

namespace BuiltinRulesTest

def theory (dh xor bp mset : Bool) (ac : UInt64 := 0) (free : Array UInt64 := #[])
    (rules : List (Api.Term × Api.Term) := []) : Api.Theory :=
  ⟨{ dh, xor, bp, mset, nat := false, free, ac }, rules⟩

def symName : Api.Symbol → String
  | .exp => "exp" | .inv => "inv" | .one => "one" | .dhNeutral => "DH_neutral" | .mult => "mult"
  | .xor => "xor" | .zero => "zero" | .pmult => "pmult" | .em => "em" | .union => "union"
  | .tplus => "tplus" | .tone => "tone" | .user i => s!"u{i}" | .userAC j => s!"ac{j}"

partial def pp : Api.Term → String
  | .var i _ => s!"x{i}"
  | .name i _ => s!"n{i}"
  | .app f [] => symName f
  | .app f args => symName f ++ "(" ++ ", ".intercalate (args.map pp) ++ ")"

/-- The rules from index `first` on. -/
def table (T : Api.Theory) (first : Nat := 0) : IO Unit :=
  for (i, (l, r, m)) in ((List.range T.builtinRules.length).zip T.builtinRules).drop first do
    IO.println s!"{i}: {pp l} -> {pp r}{if m then "  [extension]" else ""}"

/--
info: 0: exp(x1, one) -> x1
1: exp(DH_neutral, x1) -> DH_neutral
2: exp(exp(x1, x2), x3) -> exp(x1, mult(x2, x3))
3: inv(inv(x1)) -> x1
4: inv(one) -> one
5: inv(mult(inv(x1), x2)) -> mult(x1, inv(x2))
6: mult(x1, mult(inv(x1), x2)) -> x2  [extension]
7: mult(x1, inv(x1)) -> one
8: mult(x1, one) -> x1
9: mult(inv(mult(x1, x2)), mult(x2, x3)) -> mult(inv(x1), x3)  [extension]
10: mult(inv(mult(x1, x2)), x2) -> inv(x1)
11: mult(inv(x1), mult(inv(x2), x3)) -> mult(inv(mult(x1, x2)), x3)  [extension]
12: mult(inv(x1), inv(x2)) -> inv(mult(x1, x2))
-/
#guard_msgs in #eval table (theory true false false false)

/--
info: 0: xor(x1, x1) -> zero
1: xor(x1, xor(x1, x2)) -> x2  [extension]
2: xor(x1, zero) -> x1
-/
#guard_msgs in #eval table (theory false true false false)

/-- Bilinear pairing needs Diffie–Hellman; its own rules follow those of
Diffie–Hellman. -/
def bp : Api.Theory := theory true false true false

/--
info: 13: pmult(x3, pmult(x2, x1)) -> pmult(mult(x3, x2), x1)
14: pmult(one, x1) -> x1
15: em(x1, pmult(x2, x3)) -> exp(em(x1, x3), x2)
-/
#guard_msgs in #eval table bp 13

/-! ## Literal comparisons in the kernel -/

/-- The exclusive-or table, written with the constructors of `Api.Term` only. -/
example : (theory false true false false).builtinRules =
    [(.app .xor [.var 1 .msg, .var 1 .msg], .app .zero [], false),
     (.app .xor [.var 1 .msg, .app .xor [.var 1 .msg, .var 2 .msg]], .var 2 .msg, true),
     (.app .xor [.var 1 .msg, .app .zero []], .var 1 .msg, false)] := by
  decide +kernel

/-- The marks of the Diffie–Hellman table: rules 6, 9 and 11. -/
example : (theory true false false false).builtinRules.map (·.2.2) =
    [false, false, false, false, false, false, true, false, false, true, false, true, false] := by
  decide +kernel

/-- The bilinear-pairing rules, with their commutative `em` applied as `em(x1, pmult(x2, x3))`. -/
example : (bp.builtinRules.drop 13) =
    [(.app .pmult [.var 3 .msg, .app .pmult [.var 2 .msg, .var 1 .msg]],
        .app .pmult [.app .mult [.var 3 .msg, .var 2 .msg], .var 1 .msg], false),
     (.app .pmult [.app .one [], .var 1 .msg], .var 1 .msg, false),
     (.app .em [.var 1 .msg, .app .pmult [.var 2 .msg, .var 3 .msg]],
        .app .exp [.app .em [.var 1 .msg, .var 3 .msg], .var 2 .msg], false)] := by
  decide +kernel

/-- Multisets, natural numbers and user AC symbols have no builtin rules. -/
example : (⟨{ dh := false, xor := false, bp := false, mset := true, nat := true, free := #[], ac := 2 }, []⟩ :
    Api.Theory).builtinRules = [] := by
  decide +kernel

/-- The stated equations of exclusive or with a pair and its first projection:
the unmarked rules, then the user's. -/
def pairFst : List (Api.Term × Api.Term) :=
  [(.app (.user 1) [.app (.user 0) [.var 0 .msg, .var 1 .msg]], .var 0 .msg)]

example : (theory false true false false (free := #[2, 1]) (rules := pairFst)).statedRules =
    [(.app .xor [.var 1 .msg, .var 1 .msg], .app .zero []),
     (.app .xor [.var 1 .msg, .app .zero []], .var 1 .msg)] ++ pairFst := by
  decide +kernel

/-- The rules the library rewrites with, read back, are the builtin table
followed by the user rules (`Api.equations_builtinRules`), here evaluated in
the kernel. -/
example : ((theory true true true false (free := #[2, 1]) (rules := pairFst)).equations.map
      fun R => R.map fun e => (readback e.lhs, readback e.rhs)) =
    some (((theory true true true false).builtinRules.map fun r => (r.1, r.2.1)) ++ pairFst) := by
  decide +kernel

/-! ## A caller's own rules

`Api.Theory.rulesAgree` compares a list of rules with the theory's modulo B
(`Api.rulesAgree_canonical`), in the kernel. Below: lists in other variable
numberings, argument orders and associations, which it accepts, and lists it
rejects. -/

set_option maxRecDepth 100000

def v (i : Nat) : Api.Term := .var i .msg

def xorT : Api.Theory := theory false true false false

def dhT : Api.Theory := theory true false false false

open Builtin in
/-- The rules of exclusive or, renamed, with the extension rule reassociated
and its arguments swapped, and one rule twice. -/
def xorL : List (Api.Term × Api.Term) :=
  [(xor (v 7) zero, v 7), (xor (v 5) (v 5), zero), (xor (xor (v 4) (v 9)) (v 4), v 9), (xor (v 0) zero, v 0)]

example : xorT.rulesAgree xorL = true := by decide +kernel

example : xorT.rulesAgree xorT.statedRules = true := by decide +kernel

example : xorT.rulesAgree (xorT.builtinRules.map fun r => (r.1, r.2.1)) = true := by decide +kernel

open Builtin in
/-- An instance of a rule may be added, also one with names; it does not
replace the rule it is an instance of. -/
example : xorT.rulesAgree (xorL ++ [(xor (xor (v 0) (v 1)) (xor (v 0) (v 1)), zero),
    (xor (.name 0 .fresh) (.name 0 .fresh), zero)]) = true := by decide +kernel

open Builtin in
example : xorT.rulesAgree [(xor (xor (v 0) (v 1)) (xor (v 0) (v 1)), zero), (xor (v 0) zero, v 0)] = false := by
  decide +kernel

open Builtin in
/-- A rule stated for a narrower sort does not cover the stated equation. -/
example : xorT.rulesAgree [(xor (.var 0 .pub) (.var 0 .pub), zero), (xor (v 0) zero, v 0)] = false := by
  decide +kernel

open Builtin in
/-- Rejected: a missing rule, a wrong rule, the empty list. -/
example : xorT.rulesAgree [(xor (v 0) (v 0), zero)] = false := by decide +kernel

open Builtin in
example : xorT.rulesAgree [(xor (v 0) (v 0), zero), (xor (v 0) zero, zero)] = false := by decide +kernel

example : xorT.rulesAgree [] = false := by decide +kernel


open Builtin in
/-- The rules of Diffie–Hellman in a caller's numbering from `x0` and its
order, with the extension rules. -/
def dhL : List (Api.Term × Api.Term) :=
  [(exp (exp (v 0) (v 1)) (v 2), exp (v 0) (mult (v 1) (v 2))),
   (exp (v 0) one, v 0), (mult (v 0) one, v 0), (mult (v 0) (inv (v 0)), one),
   (exp dhNeutral (v 0), dhNeutral), (inv (inv (v 0)), v 0), (inv one, one),
   (mult (inv (v 0)) (inv (v 1)), inv (mult (v 0) (v 1))),
   (mult (inv (mult (v 0) (v 1))) (v 1), inv (v 0)),
   (inv (mult (inv (v 0)) (v 1)), mult (v 0) (inv (v 1))),
   (mult (v 0) (mult (inv (v 0)) (v 1)), v 1),
   (mult (inv (v 0)) (mult (inv (v 1)) (v 2)), mult (inv (mult (v 0) (v 1))) (v 2)),
   (mult (inv (mult (v 0) (v 1))) (mult (v 1) (v 2)), mult (inv (v 0)) (v 2))]

example : dhT.rulesAgree dhL = true := by decide +kernel

example : dhT.rulesAgree dhT.statedRules = true := by decide +kernel

/-- Without `inv(one) → one`. -/
example : dhT.rulesAgree (dhL.eraseIdx 6) = false := by decide +kernel

open Builtin in
/-- Rejected: a consequence of the rules that is an instance of none,
`exp(exp(x0, x1), inv(x1)) → x0`. (`xor(x0, xor(x1, xor(x0, x1))) → zero`, a
consequence of the rules of exclusive or, is an instance of `xor(x1, x1) →
zero` modulo AC.) -/
example : dhT.rulesAgree ((exp (exp (v 0) (v 1)) (inv (v 1)), v 0) :: dhL) = false := by decide +kernel

open Builtin in
/-- The rules of bilinear pairing in a caller's numbering and order, with the
arguments of `em` swapped. -/
def bpL : List (Api.Term × Api.Term) :=
  [(pmult one (v 3), v 3),
   (pmult (v 0) (pmult (v 1) (v 3)), pmult (mult (v 0) (v 1)) (v 3)),
   (em (pmult (v 0) (v 3)) (v 4), exp (em (v 3) (v 4)) (v 0))]

example : bp.rulesAgree (dhL ++ bpL) = true := by decide +kernel

/-- A user AC symbol `f` with a unit `e` (a constant), its unit rule written
on either side, and the caller's on the other. -/
def unitT (left : Bool) : Api.Theory :=
  theory false false false false (ac := 1) (free := #[0])
    (rules := [(.app (.userAC 0) (if left then [.app (.user 0) [], v 1] else [v 1, .app (.user 0) []]), v 1)])

example : (unitT false).rulesAgree [(.app (.userAC 0) [.app (.user 0) [], v 0], v 0)] = true := by
  decide +kernel

example : (unitT true).rulesAgree [(.app (.userAC 0) [v 0, .app (.user 0) []], v 0)] = true := by
  decide +kernel

example : (unitT true).rulesAgree [(.app (.userAC 0) [v 0, .app (.user 0) []], .app (.user 0) [])] = false := by
  decide +kernel

end BuiltinRulesTest
