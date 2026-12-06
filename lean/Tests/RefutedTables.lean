import TamarinAlgebra.Runtime

/-! `tamarin_theory_refute` on tables written out by hand. A `true` reply
proves that the table is not a canonical presentation (`theoryRefute_sound`);
these check that the search finds the overlaps it is meant to find and stays
quiet on convergent tables, which it can never refute. -/
namespace TamarinAlgebra.RefutedTableTests

private def work : UInt64 := 10000

-- unionUD(add(x, y)) = x with add AC (the equation of the csf26-ac theories):
-- unionUD 16 is the user free symbol of arity 1, add 16 the user AC symbol.
-- The left side matches itself in two ways and reduces to x and to y.
private def unionRows : Array (Array UInt64) :=
  #[#[0,0,2], #[0,1,2], #[4,16,0,1], #[2,16,2]]
private def unionRules : Array UInt64 := #[3,0]
#guard Executable.theoryRefute 0 #[1] 1 unionRows unionRules work
-- With the rules of DH, of DH and bilinear pairing, and of every builtin.
#guard Executable.theoryRefute 1 #[1] 1 unionRows unionRules work
#guard Executable.theoryRefute 3 #[1] 1 unionRows unionRules work
#guard Executable.theoryRefute 31 #[1] 1 unionRows unionRules work
-- The certifier refuses it; the two verdicts never agree (`theoryRefute_certified`).
#guard Executable.theoryCertify 0 #[1] 1 unionRows unionRules 384 == .rejected
-- A tree the allowance does not cover is not searched: no verdict.
#guard !Executable.theoryRefute 0 #[1] 1 unionRows unionRules 0
-- Invalid flags and an undecodable table are never refuted.
#guard !Executable.theoryRefute 4 #[1] 1 unionRows unionRules work
#guard !Executable.theoryRefute 0 #[1] 1 unionRows #[3,4] work

-- Two rules overlapping at the root of a left side: f(x) = c and f(a) = b,
-- with f 16 of arity 1 and constants a 17, b 18, c 19.
private def rootRows : Array (Array UInt64) :=
  #[#[0,0,2], #[2,16,0], #[2,19], #[2,17], #[2,16,3], #[2,18]]
#guard Executable.theoryRefute 0 #[1,0,0,0] 0 rootRows #[1,2, 4,5] work
-- f(x) = c and f(a) = c are convergent.
#guard !Executable.theoryRefute 0 #[1,0,0,0] 0 rootRows #[1,2, 4,2] work

/-! Convergent tables are never refuted. -/

-- Every valid combination of builtins alone (certified, `theoryCertify_builtin`).
#guard (List.range 32).all fun f => !Executable.theoryRefute f.toUInt64 #[] 0 #[] #[] work
-- Pairing as user rules: fst 17 and snd 18 of pair 16.
private def pairFree : Array UInt64 := #[2,1,1]
private def pairRows : Array (Array UInt64) :=
  #[#[0,0,2], #[0,1,2], #[2,16,0,1], #[2,17,2], #[2,18,2]]
private def pairRules : Array UInt64 := #[3,0,4,1]
#guard Executable.theoryCertify 0 pairFree 0 pairRows pairRules 0 == .accepted
#guard !Executable.theoryRefute 0 pairFree 0 pairRows pairRules work
#guard !Executable.theoryRefute 7 pairFree 0 pairRows pairRules work
-- dup(x) = twice(x, x), dup 16 and twice 17: convergent, refused by the
-- certifier (the rule copies its variable), and not refuted.
private def dupRows : Array (Array UInt64) := #[#[0,0,2], #[2,16,0], #[2,17,0,0]]
#guard Executable.theoryCertify 0 #[1,2] 0 dupRows #[1,2] 384 == .rejected
#guard !Executable.theoryRefute 0 #[1,2] 0 dupRows #[1,2] work
-- merge(red, red) = red with merge AC (red 16, blue 17): convergent modulo AC.
private def mergeRows : Array (Array UInt64) := #[#[2,16], #[4,16,0,0]]
#guard !Executable.theoryRefute 0 #[0,0] 1 mergeRows #[1,0] work
-- f(x) = f(x) does not terminate; the search refutes only confluence and
-- finds no second normal form.
#guard !Executable.theoryRefute 0 #[1] 0 #[#[0,0,2], #[2,16,0]] #[1,1] work

end TamarinAlgebra.RefutedTableTests
