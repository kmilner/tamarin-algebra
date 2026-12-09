import TamarinAlgebra.Contract

/-! # A variant family checked by `native_decide`

A client that imports `TamarinAlgebra.Contract` and proves
`variantsCheck T ts family fuel = .answer rows`, or only that the reply is an
answer, for a Diffie–Hellman family of 48 members. `decide +kernel` does not
finish on such families within the memory of a CI runner, so the proof uses
`native_decide`: the call is compiled and evaluated (here by the interpreter,
the library's code not being precompiled into `lean`), and the proof depends on
the axiom `native_decide` adds, besides `propext`, `Classical.choice` and
`Quot.sound`. The library itself uses no `native_decide`; the export audit
loads the library's modules only, not the tests.

The family is the one `variants dhT [exp x y] 100` returns in compiled code,
written out: 48 members, as many as Maude 3.5.1 lists for `get variants` of
`exp(x, y)` in tamarin-rs's module (`Tests/ApiRuleVariants.lean`). Run with
`lake env lean Tests/ApiNativeDecide.lean`. -/

open TamarinAlgebra Api

namespace ApiNativeDecide

def x : Api.Term := .var 0 .msg
def y : Api.Term := .var 1 .msg
def pair (a b : Api.Term) : Api.Term := .app (.user 0) [a, b]
def fst (a : Api.Term) : Api.Term := .app (.user 1) [a]
def snd (a : Api.Term) : Api.Term := .app (.user 2) [a]
def exp (a b : Api.Term) : Api.Term := .app .exp [a, b]
def mult (a b : Api.Term) : Api.Term := .app .mult [a, b]
def inv (a : Api.Term) : Api.Term := .app .inv [a]

/-- Diffie–Hellman with pairing (`pair`, `fst`, `snd`) and a hash, user symbol 3. -/
def dhT : Api.Theory where
  signature := { dh := true, xor := false, bp := false, mset := false, nat := false, free := #[2, 1, 1, 1], ac := 0 }
  rules := [(fst (pair (.var 0 .msg) (.var 1 .msg)), .var 0 .msg),
            (snd (pair (.var 0 .msg) (.var 1 .msg)), .var 1 .msg)]

/-- A variable a variant introduces: identifier `2^63 + n`. -/
def v (n : Nat) : Api.Term := .var (2 ^ 63 + n) .msg

def family : List Subst := [
  [(⟨0, .msg⟩, v 0), (⟨1, .msg⟩, v 1)],
  [(⟨0, .msg⟩, v 0), (⟨1, .msg⟩, .app .one [])],
  [(⟨0, .msg⟩, .app .dhNeutral []), (⟨1, .msg⟩, v 0)],
  [(⟨0, .msg⟩, exp (v 0) (v 1)), (⟨1, .msg⟩, v 2)],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 0) (v 2))), (⟨1, .msg⟩, mult (v 3) (inv (v 0)))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (v 1))), (⟨1, .msg⟩, inv (v 0))],
  [(⟨0, .msg⟩, exp (v 1) (v 2)), (⟨1, .msg⟩, mult (v 0) (inv (v 2)))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (inv (v 0)))), (⟨1, .msg⟩, mult (v 0) (v 3))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 0) (inv (v 2)))), (⟨1, .msg⟩, v 2)],
  [(⟨0, .msg⟩, exp (v 2) (inv (v 0))), (⟨1, .msg⟩, mult (v 0) (v 1))],
  [(⟨0, .msg⟩, exp (v 0) (v 1)), (⟨1, .msg⟩, inv (v 1))],
  [(⟨0, .msg⟩, exp (v 0) (inv (v 1))), (⟨1, .msg⟩, v 1)],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (v 3))), (⟨1, .msg⟩, mult (v 4) (inv (mult (v 0) (v 1))))],
  [(⟨0, .msg⟩, exp (v 3) (mult (v 0) (v 1))), (⟨1, .msg⟩, inv (mult (v 0) (v 2)))],
  [(⟨0, .msg⟩, exp (v 2) (v 3)), (⟨1, .msg⟩, mult (v 0) (inv (mult (v 1) (v 3))))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 3) (inv (mult (v 0) (v 1))))), (⟨1, .msg⟩, mult (v 0) (v 4))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (inv (mult (v 1) (v 3))))), (⟨1, .msg⟩, v 3)],
  [(⟨0, .msg⟩, exp (v 3) (inv (mult (v 0) (v 2)))), (⟨1, .msg⟩, mult (v 0) (v 1))],
  [(⟨0, .msg⟩, exp (v 1) (v 2)), (⟨1, .msg⟩, inv (mult (v 0) (v 2)))],
  [(⟨0, .msg⟩, exp (v 1) (inv (mult (v 0) (v 2)))), (⟨1, .msg⟩, v 2)],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 3) (inv (v 0)))), (⟨1, .msg⟩, mult (v 4) (inv (v 1)))],
  [(⟨0, .msg⟩, exp (v 3) (mult (v 0) (inv (v 1)))), (⟨1, .msg⟩, inv (v 2))],
  [(⟨0, .msg⟩, exp (v 3) (inv (v 1))), (⟨1, .msg⟩, mult (v 0) (inv (v 2)))],
  [(⟨0, .msg⟩, exp (v 2) (inv (v 0))), (⟨1, .msg⟩, inv (v 1))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (mult (v 3) (inv (v 0))))), (⟨1, .msg⟩, mult (v 0) (mult (v 4) (inv (v 2))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 0) (mult (v 3) (inv (v 2))))), (⟨1, .msg⟩, mult (v 2) (inv (v 3)))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 3) (inv (v 0)))), (⟨1, .msg⟩, mult (v 0) (mult (v 1) (inv (v 3))))],
  [(⟨0, .msg⟩, exp (v 0) (mult (v 2) (inv (v 1)))), (⟨1, .msg⟩, mult (v 1) (inv (v 2)))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 3) (mult (v 4) (inv (mult (v 0) (v 1)))))), (⟨1, .msg⟩, mult (v 0) (mult (v 5) (inv (v 3))))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (mult (v 4) (inv (mult (v 1) (v 3)))))), (⟨1, .msg⟩, mult (v 3) (inv (v 4)))],
  [(⟨0, .msg⟩, exp (v 3) (mult (v 4) (inv (mult (v 0) (v 2))))), (⟨1, .msg⟩, mult (v 0) (mult (v 1) (inv (v 4))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 3) (inv (mult (v 0) (v 2))))), (⟨1, .msg⟩, mult (v 2) (inv (v 3)))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (mult (v 4) (inv (v 3))))), (⟨1, .msg⟩, mult (v 3) (mult (v 5) (inv (mult (v 0) (v 1)))))],
  [(⟨0, .msg⟩, exp (v 3) (mult (v 0) (mult (v 1) (inv (v 4))))), (⟨1, .msg⟩, mult (v 4) (inv (mult (v 0) (v 2))))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 3) (inv (v 4)))), (⟨1, .msg⟩, mult (v 0) (mult (v 4) (inv (mult (v 1) (v 3)))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (inv (v 3)))), (⟨1, .msg⟩, mult (v 3) (inv (mult (v 0) (v 2))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 4) (mult (v 5) (inv (v 0))))), (⟨1, .msg⟩, mult (v 2) (inv (mult (v 3) (v 4))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 4) (inv (v 0)))), (⟨1, .msg⟩, mult (v 2) (inv (mult (v 3) (v 4))))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 0) (mult (v 4) (inv (v 1))))), (⟨1, .msg⟩, inv (mult (v 3) (v 4)))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 3) (inv (v 0)))), (⟨1, .msg⟩, inv (mult (v 2) (v 3)))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (inv (mult (v 3) (v 4))))), (⟨1, .msg⟩, mult (v 4) (mult (v 5) (inv (v 0))))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (inv (mult (v 3) (v 4))))), (⟨1, .msg⟩, mult (v 4) (inv (v 0)))],
  [(⟨0, .msg⟩, exp (v 2) (inv (mult (v 3) (v 4)))), (⟨1, .msg⟩, mult (v 0) (mult (v 4) (inv (v 1))))],
  [(⟨0, .msg⟩, exp (v 1) (inv (mult (v 2) (v 3)))), (⟨1, .msg⟩, mult (v 3) (inv (v 0)))],
  [(⟨0, .msg⟩, exp (v 1) (mult (v 2) (mult (v 4) (inv (mult (v 0) (v 6)))))), (⟨1, .msg⟩, mult (v 0) (mult (v 5) (inv (mult (v 3) (v 4)))))],
  [(⟨0, .msg⟩, exp (v 0) (mult (v 2) (mult (v 4) (inv (mult (v 1) (v 5)))))), (⟨1, .msg⟩, mult (v 1) (inv (mult (v 3) (v 4))))],
  [(⟨0, .msg⟩, exp (v 2) (mult (v 4) (inv (mult (v 0) (v 5))))), (⟨1, .msg⟩, mult (v 0) (mult (v 1) (inv (mult (v 3) (v 4)))))],
  [(⟨0, .msg⟩, exp (v 0) (mult (v 3) (inv (mult (v 1) (v 4))))), (⟨1, .msg⟩, mult (v 1) (inv (mult (v 2) (v 3))))]]

/-- The family is complete and every member a variant: the reply is an answer,
with one row for each member. -/
theorem expXY : (match variantsCheck dhT [exp x y] family 100 with
    | .answer rows => rows.length | _ => 0) = 48 := by
  native_decide

/--
info: 'ApiNativeDecide.expXY' depends on axioms: [propext, Classical.choice, Quot.sound, expXY._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms expXY

end ApiNativeDecide
