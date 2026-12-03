import TamarinAlgebra.Runtime

namespace TamarinAlgebra.TheoryUnifyCheckTests

/-! The check of a proposed family of unifiers. A family is written as the rows
of a reply of `tamarin_theory_maude_unify` after its status row: for each
member an empty row, then one binding row per variable of the query, a binding
row being the variable's identifier, its sort code and the postfix tokens of
its term (a variable token is `0, id, sort`). Replies: `#[#[1]]` accepted,
`#[#[2, reason, index]]` refused (1 rows in another order or not naming the
query's variables, 2 a term of the wrong sort, 3 not a unifier, 4 the member
`index` of the total unifier's family is an instance of no member), `#[#[0]]`
malformed, `#[#[4]]` interrupted. -/

private abbrev check := Executable.theoryUnifyCheck fun _ => false

/-! ### Exclusive or

The theory and query of `Tests/MaudeUnifyExport.lean`: exclusive or (flag 2)
and pairing, `x0 + x1 =? x2 + x3` with `x0, x1 : Fresh` and `x2, x3 : Msg`. -/

private def free : Array UInt64 := #[1, 2, 1]

private def sums : Array (Array UInt64) :=
  #[#[0,0,1], #[0,1,1], #[4,1,0,1], #[0,2,2], #[0,3,2], #[4,1,3,4]]

private def roots : Array UInt64 := #[2,5]

/-- Maude 3.5.1's two unifiers of the query, as its reply lists them. -/
private def first : Array (Array UInt64) := #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,4,1], #[3,2,0,5,1]]
private def second : Array (Array UInt64) := #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,5,1], #[3,2,0,4,1]]

-- The rows of the Maude port's reply, after its status row, and Maude's
-- family itself, in either order, are accepted.
#guard check 2 free 0 sums roots
  ((Executable.theoryMaudeUnify (fun _ => false) 2 free 0 #[] 1048576 sums roots).extract 1) #[] == #[#[1]]
#guard check 2 free 0 sums roots (first ++ second) #[] == #[#[1]]
#guard check 2 free 0 sums roots (second ++ first) #[] == #[#[1]]
-- So is the reply of the total unifier itself, and a family with a repeated member.
#guard check 2 free 0 sums roots ((Executable.theoryUnify (fun _ => false) 2 free 0 sums roots).extract 1) #[]
  == #[#[1]]
#guard check 2 free 0 sums roots (first ++ second ++ first) #[] == #[#[1]]

-- Hints order the search and nothing else: wrong, out of range or missing.
#guard check 2 free 0 sums roots (first ++ second) #[0, 0] == #[#[1]]
#guard check 2 free 0 sums roots (first ++ second) #[1, 0] == #[#[1]]
#guard check 2 free 0 sums roots (first ++ second) #[7, 99, 3] == #[#[1]]

-- A member dropped: the member of the total unifier's family that it covered
-- is reported (reason 4), whatever the hints.
#guard check 2 free 0 sums roots first #[] == #[#[2, 4, 0]]
#guard check 2 free 0 sums roots first #[0, 0] == #[#[2, 4, 0]]
#guard check 2 free 0 sums roots second #[] == #[#[2, 4, 1]]
#guard check 2 free 0 sums roots #[] #[] == #[#[2, 4, 0]]

-- A member that is not a unifier: `x3 ↦ #2` makes the right side `#2 + #2`.
#guard check 2 free 0 sums roots
  (first ++ #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,5,1], #[3,2,0,5,1]]) #[] == #[#[2, 3, 1]]

-- An ill-sorted binding: `x0 : Fresh` bound to a variable of sort Msg.
#guard check 2 free 0 sums roots
  (#[#[], #[0,1,0,4,2], #[1,1,0,5,1], #[2,2,0,4,2], #[3,2,0,5,1]] ++ second) #[] == #[#[2, 2, 0]]

-- Rows in another order than member 0, and rows that miss a variable or name
-- one with another sort.
#guard check 2 free 0 sums roots
  (first ++ #[#[], #[1,1,0,5,1], #[0,1,0,4,1], #[2,2,0,5,1], #[3,2,0,4,1]]) #[] == #[#[2, 1, 1]]
#guard check 2 free 0 sums roots (first ++ #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,5,1]]) #[]
  == #[#[2, 1, 1]]
#guard check 2 free 0 sums roots (#[#[], #[0,2,0,4,1], #[1,1,0,5,1], #[2,2,0,4,1], #[3,2,0,5,1]] ++ second) #[]
  == #[#[2, 1, 0]]

-- Malformed: rows that do not begin with an empty row or do not decode, a
-- query that does not decode, arguments that are no signature.
#guard check 2 free 0 sums roots (first.extract 1) #[] == #[#[0]]
#guard check 2 free 0 sums roots (first ++ #[#[], #[0,1,9,4,1], #[1,1,0,5,1], #[2,2,0,5,1], #[3,2,0,4,1]]) #[]
  == #[#[0]]
#guard check 2 free 0 sums #[2] (first ++ second) #[] == #[#[0]]
#guard check 4 free 0 sums roots (first ++ second) #[] == #[#[0]]

-- A caller that says stop.
#guard Executable.theoryUnifyCheck (fun _ => true) 2 free 0 sums roots (first ++ second) #[] == #[#[4]]

/-! ### A commutative symbol

`em('P', x) =? em('P', y)` with the commutative `em` of bilinear pairing
(flags 5) and `x, y : Msg`: the total unifier lists `x, y ↦ #1` and
`x, y ↦ 'P'`, the second an instance of the first, so a family of the first
alone is complete. -/

private def em : Array (Array UInt64) := #[#[1,0,0], #[0,0,2], #[0,1,2], #[3,0,0,1], #[3,0,0,2]]

#guard Executable.theoryUnify (fun _ => false) 5 #[] 0 em #[3,4] ==
  #[#[1], #[], #[0,2,0,2,2], #[1,2,0,2,2], #[], #[0,2,1,0,0], #[1,2,1,0,0]]
#guard check 5 #[] 0 em #[3,4] #[#[], #[0,2,0,2,2], #[1,2,0,2,2]] #[] == #[#[1]]
#guard check 5 #[] 0 em #[3,4] #[#[], #[1,2,0,2,2], #[0,2,0,2,2]] #[] == #[#[1]]
#guard check 5 #[] 0 em #[3,4] #[#[], #[0,2,1,0,0], #[1,2,1,0,0]] #[] == #[#[2, 4, 0]]
-- A variable of the query in the ranges: `x ↦ y, y ↦ y` is read as it is
-- written, a most general unifier. `x ↦ y, y ↦ x` is applied simultaneously,
-- not chased, and is no unifier.
#guard check 5 #[] 0 em #[3,4] #[#[], #[0,2,0,1,2], #[1,2,0,1,2]] #[] == #[#[1]]
#guard check 5 #[] 0 em #[3,4] #[#[], #[0,2,0,0,2], #[1,2,0,0,2]] #[] == #[#[1]]
#guard check 5 #[] 0 em #[3,4] #[#[], #[0,2,0,1,2], #[1,2,0,0,2]] #[] == #[#[2, 3, 0]]

/-! ### No unifier

Two distinct public names: the total unifier's family is empty, so the empty
family is complete, and a proposed member is no unifier. -/

#guard check 2 free 0 #[#[1,0,0], #[1,1,0]] #[0,1] #[] #[] == #[#[1]]
#guard check 2 free 0 #[#[1,0,0], #[1,1,0]] #[0,1] #[#[]] #[] == #[#[2, 3, 0]]

end TamarinAlgebra.TheoryUnifyCheckTests
