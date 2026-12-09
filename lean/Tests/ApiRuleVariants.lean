import TamarinAlgebra.Api

/-! # Variants of rule-shaped queries, in compiled code

`Api.variants` on the terms of protocol rules: the variables of a rule first,
then its terms with an equational symbol at the top, as tamarin-rs asks for
the variants of a rule (`variants_proto_rule`). Each query has a variable
under `xor`, `exp`, `em` or a multiset union. Run compiled, not interpreted:

    lake exe api-rule-variants

For each query the test checks, within a time bound, that `variants` answers
with as many variants as Maude 3.5.1 lists for `get variants` of the same
term in tamarin-rs's module (the counts were taken from Maude), and that
`variantsCheck` accepts the family of that answer. A bound is far above the
time the call takes (milliseconds, about a second for Joux), so that only a
search that does not end fails it: called with ranks that do not order terms
totally (`Api.maudeRanks`), the search of `[x, y, x ⊕ y]` or `[exp(x, y)]`
did not end. The fuel comes from the command line, so that no call is a
closed term the compiler could evaluate before `main` runs. -/

open TamarinAlgebra Api

namespace ApiRuleVariants

def x : Api.Term := .var 0 .msg
def y : Api.Term := .var 1 .msg
def z : Api.Term := .var 2 .msg
def k : Api.Term := .var 3 .fresh
def k2 : Api.Term := .var 4 .fresh
def k3 : Api.Term := .var 5 .fresh
def g : Api.Term := .name 0 .pub
def pair (a b : Api.Term) : Api.Term := .app (.user 0) [a, b]
def fst (a : Api.Term) : Api.Term := .app (.user 1) [a]
def snd (a : Api.Term) : Api.Term := .app (.user 2) [a]
def h (a : Api.Term) : Api.Term := .app (.user 3) [a]
def exp (a b : Api.Term) : Api.Term := .app .exp [a, b]
def xor (a b : Api.Term) : Api.Term := .app .xor [a, b]
def pmult (a b : Api.Term) : Api.Term := .app .pmult [a, b]
def em (a b : Api.Term) : Api.Term := .app .em [a, b]
def union (a b : Api.Term) : Api.Term := .app .union [a, b]

/-- Pairing (`pair`, `fst`, `snd`) and a hash `h` as user symbols, with the
builtins given. -/
def theory (dh xor bp mset : Bool) : Api.Theory where
  signature := { dh, xor, bp, mset, nat := false, free := #[2, 1, 1, 1], ac := 0 }
  rules := [(fst (pair (.var 0 .msg) (.var 1 .msg)), .var 0 .msg),
            (snd (pair (.var 0 .msg) (.var 1 .msg)), .var 1 .msg)]

def xorT := theory false true false false
def dhT := theory true false false false
def bpT := theory true false true false
def msetT := theory false false false true

structure Case where
  name : String
  T : Api.Theory
  ts : List Api.Term
  /-- The number of variants Maude 3.5.1 lists. -/
  maude : Nat
  /-- The time bound of each call, in milliseconds. -/
  bound : Nat := 10000

def cases : List Case := [
  { name := "x ⊕ y", T := xorT, ts := [xor x y], maude := 7 },
  { name := "x, y, x ⊕ y", T := xorT, ts := [x, y, xor x y], maude := 7 },
  { name := "exp('g', ~k)", T := dhT, ts := [exp g k], maude := 1 },
  { name := "exp(x, y)", T := dhT, ts := [exp x y], maude := 48 },
  { name := "exp(x, ~k)", T := dhT, ts := [exp x k], maude := 7 },
  -- CH07, rule tag1: h(r1 ⊕ ~r2 ⊕ ~k)
  { name := "CH07 tag1", T := xorT, ts := [k, k2, x, xor x (xor k2 k)], maude := 9 },
  -- CH07, rule reader2: lh(rot(~id, hash) ⊕ hash), ~k ⊕ ~r1 ⊕ r2
  { name := "CH07 reader2", T := xorT, ts := [k, k2, x, y, z, xor (pair k3 y) y, xor k (xor k2 x)],
    maude := 18 },
  -- NAXOS, rule Init_1: 'g'^h1(<~eskI, ~lkI>)
  { name := "NAXOS Init_1", T := dhT, ts := [k, k2, exp g (h (pair k k2))], maude := 1 },
  -- NAXOS, rule Init_2: Y^~lkI, pkR^h1(<~eskI, ~lkI>), Y^h1(<~eskI, ~lkI>)
  { name := "NAXOS Init_2", T := dhT, ts := [k, k2, y, x, exp y k, exp x (h (pair k k2)), exp y (h (pair k k2))],
    maude := 105 },
  -- Joux: em(X, Y)^~sk
  { name := "Joux", T := bpT, ts := [k, x, y, exp (em x y) k], maude := 160, bound := 30000 },
  -- a bilinear pairing with a point of the agent's key: em(X, pmult(~k, 'P'))
  { name := "em(x, pmult(~k, 'g'))", T := bpT, ts := [k, x, em x (pmult k g)], maude := 6 },
  { name := "x, y, x ∪ y", T := msetT, ts := [x, y, union x y], maude := 1 }]

/-- `f ()` on a dedicated thread, its value and the milliseconds it took, or
`none` past `bound` milliseconds. -/
def timed {α : Type} (bound : Nat) (f : Unit → α) : IO (Option (α × Nat)) := do
  let work ← IO.asTask (prio := .dedicated) do
    let t0 ← IO.monoMsNow
    let a := f ()
    let t1 ← IO.monoMsNow
    return (a, t1 - t0)
  let timer ← IO.asTask (prio := .dedicated) do
    IO.sleep bound.toUInt32
    throw <| IO.userError "timeout"
  match ← IO.waitAny [work, timer] with
  | .ok r => return some r
  | .error _ => return none

def count : Reply (List Variant) → Option Nat
  | .answer rows => some rows.length
  | _ => none

def run (fuel : Nat) : IO UInt32 := do
  let mut failed := 0
  for c in cases do
    match ← timed c.bound fun _ => variants c.T c.ts fuel with
    | none =>
      IO.println s!"FAIL {c.name}: variants gave no reply within {c.bound} ms"
      failed := failed + 1
    | some (r, ms) =>
      match r with
      | .answer rows =>
        if rows.length != c.maude then
          IO.println s!"FAIL {c.name}: {rows.length} variants, Maude lists {c.maude}"
          failed := failed + 1
        else
          match ← timed c.bound fun _ => count (variantsCheck c.T c.ts (rows.map (·.subst)) fuel) with
          | none =>
            IO.println s!"FAIL {c.name}: variantsCheck gave no reply within {c.bound} ms"
            failed := failed + 1
          | some (some n, ms') =>
            if n == c.maude then
              IO.println s!"ok   {c.name}: {n} variants in {ms} ms, checked in {ms'} ms"
            else
              IO.println s!"FAIL {c.name}: variantsCheck answered {n} rows"
              failed := failed + 1
          | some (none, _) =>
            IO.println s!"FAIL {c.name}: variantsCheck did not accept the family of variants"
            failed := failed + 1
      | .gaveUp =>
        IO.println s!"FAIL {c.name}: variants gave up after {ms} ms"
        failed := failed + 1
      | .malformed =>
        IO.println s!"FAIL {c.name}: malformed"
        failed := failed + 1
  if failed == 0 then return 0
  IO.println s!"{failed} of {cases.length} failed"
  return 1

end ApiRuleVariants

def main (args : List String) : IO UInt32 := do
  let fuel := (args.head?.bind String.toNat?).getD 100
  let code ← ApiRuleVariants.run fuel
  -- a call past its bound is still running on its thread: leave without waiting for it
  IO.Process.exit code.toUInt8
