import TamarinAlgebra.Runtime

namespace TamarinAlgebra.TheoryUnifyCheckedTests

/-! The total unifier and the check of a proposed family in one call: the
reply of `theoryUnifyCheck` on the family, one row, then the reply of
`theoryUnify` (`theoryUnifyChecked_eq`). The queries and families are those
of `Tests/TheoryUnifyCheck.lean`. -/

private def quiet : Unit → Bool := fun _ => false

private abbrev checked := Executable.theoryUnifyChecked quiet

/-- What `theoryUnifyChecked_eq` says the reply is, with the given hints. -/
private def expected (flags : UInt64) (free : Array UInt64) (ac : UInt64) (ns : Array (Array UInt64))
    (es : Array UInt64) (family : Array (Array UInt64)) (hints : Array UInt64 := #[]) :
    Array (Array UInt64) :=
  Executable.theoryUnifyCheck quiet flags free ac ns es family hints ++
    Executable.theoryUnify quiet flags free ac ns es

/-! ### Exclusive or -/

private def free : Array UInt64 := #[1, 2, 1]

private def sums : Array (Array UInt64) :=
  #[#[0,0,1], #[0,1,1], #[4,1,0,1], #[0,2,2], #[0,3,2], #[4,1,3,4]]

private def roots : Array UInt64 := #[2,5]

private def first : Array (Array UInt64) := #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,4,1], #[3,2,0,5,1]]
private def second : Array (Array UInt64) := #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,5,1], #[3,2,0,4,1]]

private def unifier : Array (Array UInt64) := Executable.theoryUnify quiet 2 free 0 sums roots

-- Accepted families: the verdict row, then the unifier's reply.
#guard checked 2 free 0 sums roots (first ++ second) == #[#[1]] ++ unifier
#guard checked 2 free 0 sums roots (second ++ first) == #[#[1]] ++ unifier
#guard checked 2 free 0 sums roots (unifier.extract 1) == #[#[1]] ++ unifier
#guard checked 2 free 0 sums roots (first ++ second ++ first) == #[#[1]] ++ unifier
#guard checked 2 free 0 sums roots
  ((Executable.theoryMaudeUnify quiet 2 free 0 #[] 1048576 sums roots).extract 1) == #[#[1]] ++ unifier

-- Refusals, with the index of `theoryUnifyCheck` under any hints.
#guard checked 2 free 0 sums roots first == #[#[2, 4, 0]] ++ unifier
#guard checked 2 free 0 sums roots second == #[#[2, 4, 1]] ++ unifier
#guard checked 2 free 0 sums roots #[] == #[#[2, 4, 0]] ++ unifier
#guard checked 2 free 0 sums roots
  (first ++ #[#[], #[0,1,0,4,1], #[1,1,0,5,1], #[2,2,0,5,1], #[3,2,0,5,1]]) == #[#[2, 3, 1]] ++ unifier
#guard checked 2 free 0 sums roots
  (#[#[], #[0,1,0,4,2], #[1,1,0,5,1], #[2,2,0,4,2], #[3,2,0,5,1]] ++ second) == #[#[2, 2, 0]] ++ unifier
#guard checked 2 free 0 sums roots
  (first ++ #[#[], #[1,1,0,5,1], #[0,1,0,4,1], #[2,2,0,5,1], #[3,2,0,4,1]]) == #[#[2, 1, 1]] ++ unifier

-- Every reply above is the one the statement gives, whatever the hints.
#guard [first ++ second, second ++ first, first, second, #[], first ++ second ++ first].all fun f =>
  checked 2 free 0 sums roots f == expected 2 free 0 sums roots f &&
    checked 2 free 0 sums roots f == expected 2 free 0 sums roots f #[1, 0] &&
    checked 2 free 0 sums roots f == expected 2 free 0 sums roots f #[7, 99, 3]

-- Malformed rows, a query that does not decode, arguments that are no signature.
#guard checked 2 free 0 sums roots (first.extract 1) == #[#[0]] ++ unifier
#guard checked 2 free 0 sums #[2] (first ++ second) == #[#[0], #[0]]
#guard checked 4 free 0 sums roots (first ++ second) == #[#[0], #[0]]
#guard checked 2 free 0 sums #[2] (first ++ second) == expected 2 free 0 sums #[2] (first ++ second)
#guard checked 4 free 0 sums roots (first ++ second) == expected 4 free 0 sums roots (first ++ second)

-- A caller that says stop.
#guard Executable.theoryUnifyChecked (fun _ => true) 2 free 0 sums roots (first ++ second) == #[#[4], #[4]]

/-! ### A commutative symbol -/

private def em : Array (Array UInt64) := #[#[1,0,0], #[0,0,2], #[0,1,2], #[3,0,0,1], #[3,0,0,2]]

#guard checked 5 #[] 0 em #[3,4] #[#[], #[0,2,0,2,2], #[1,2,0,2,2]] ==
  #[#[1], #[1], #[], #[0,2,0,2,2], #[1,2,0,2,2], #[], #[0,2,1,0,0], #[1,2,1,0,0]]
#guard checked 5 #[] 0 em #[3,4] #[#[], #[0,2,1,0,0], #[1,2,1,0,0]] ==
  #[#[2, 4, 0], #[1], #[], #[0,2,0,2,2], #[1,2,0,2,2], #[], #[0,2,1,0,0], #[1,2,1,0,0]]
#guard checked 5 #[] 0 em #[3,4] #[#[], #[0,2,0,1,2], #[1,2,0,0,2]] ==
  expected 5 #[] 0 em #[3,4] #[#[], #[0,2,0,1,2], #[1,2,0,0,2]]

/-! ### No unifier -/

#guard checked 2 free 0 #[#[1,0,0], #[1,1,0]] #[0,1] #[] == #[#[1], #[1]]
#guard checked 2 free 0 #[#[1,0,0], #[1,1,0]] #[0,1] #[#[]] == #[#[2, 3, 0], #[1]]

/-! ### Hints

The hints the export computes: for each member of the unifier's family the
proposed member of the same shape, the one at the same place first. -/

-- The unifier lists `second`, then `first`.
#guard unifier == #[#[1]] ++ second ++ first
#guard UnifyChecked.hints unifier (second ++ first) == #[0, 1]
#guard UnifyChecked.hints unifier (first ++ second) == #[1, 0]
#guard UnifyChecked.hints unifier (first ++ second ++ first) == #[1, 0]
-- Rows that differ in the numbering of their variables: the variables of
-- the ranges renamed to 7 and 6.
#guard UnifyChecked.hints unifier (#[#[], #[0,1,0,7,1], #[1,1,0,6,1], #[2,2,0,6,1], #[3,2,0,7,1]] ++ second)
  == #[0, 1]
-- Of the same shape only, or of none: the member at the same place.
#guard UnifyChecked.hints unifier first == #[0, 0]
#guard UnifyChecked.hints unifier #[] == #[0, 1]
#guard UnifyChecked.hints #[#[1]] (first ++ second) == #[]

end TamarinAlgebra.TheoryUnifyCheckedTests
