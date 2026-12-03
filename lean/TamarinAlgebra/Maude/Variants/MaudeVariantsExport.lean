import TamarinAlgebra.Maude.Variants.MaudeVariantsSearch
import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Spec.Wire.Theory

/-!
# The request of Maude's `get variants` for a query of the Maude backend

How the contract export `tamarin_theory_maude_variants`
(`TamarinAlgebra.TheoryMaudeVariants`) reads the module the Maude backend writes:
the symbols of the theory of a Tamarin file (`flags`, `free`, `ac`, as for
`tamarin_theory_unify`) as the module's operators, with the operators `list`,
`cons` and `nil` after them (`layout`); the rank rows of
`TamarinAlgebra.MaudeUnifyExport` (rows 0 to 5) and a row 6 with the ranks of the
module's operators `list`, `cons` and `nil` (`rankTable`); and node rows
(`decodeRows`). A node row is `0, id, sort` (the variable `x<id>`),
`1, k, sort` (the name constant of argument `k`), `kind, id, children…` for a
symbol of the theory (kind 2 free, 3 C, 4 AC, with at least two children), or
`5, children…` for the arguments of a fact, which stand for
`list(cons(c1, cons(c2, … nil)))`. Children are earlier rows. The code of a
variable's name is its identifier; `numbered` numbers the variables of a root
by first occurrence.
-/
namespace TamarinAlgebra.MaudeVariantsExport
open TamarinAlgebra MaudeUnify MaudeVariants

/-- The rank word at `row`, `i`, or 0. -/
def word (w : Array (Array UInt64)) (row i : Nat) : Nat := ((w.getD row #[]).getD i 0).toNat

/-- A wire sort as a sort of the module. -/
def msOfWire (c : UInt64) : MS := ((sortOfCode c.toNat).map MS.ofSort).getD .msg

/-- The symbols of the theory and the three list operators after the free
symbols: `list` at `wrap`, `cons` at `wrap + 1`, `nil` at `wrap + 2`. -/
structure Layout where
  syms : Syms
  wrap : Nat
  /-- Which ids name a free, a C and an AC symbol of the theory. -/
  freeOk : Array Bool
  commOk : Array Bool
  acOk : Array Bool

def layout (sig : Theory.Signature) : Layout :=
  let wrap := Theory.base.toNat + sig.free.size
  let free0 : Array (Array MS × MS) := Array.replicate (wrap + 3) (#[], .msg)
  let comm0 : Array MS := Array.replicate 1 .msg
  let ac0 : Array MS := Array.replicate (Theory.base.toNat + sig.ac.toNat) .msg
  let (free, comm, ac) := sig.symbols.foldl (fun (free, comm, ac) d =>
    let out := msOfWire d.output
    match d.kind with
    | 2 => (free.setIfInBounds d.id.toNat ((d.inputs.map msOfWire).toArray, out), comm, ac)
    | 3 => (free, comm.setIfInBounds d.id.toNat out, ac)
    | _ => (free, comm, ac.setIfInBounds d.id.toNat out)) (free0, comm0, ac0)
  let ok := fun (k n : Nat) => sig.symbols.foldl (fun (a : Array Bool) d =>
    if d.kind.toNat == k then a.setIfInBounds d.id.toNat true else a) (Array.replicate n false)
  let free := free.setIfInBounds wrap (#[.top], .top)
  let free := free.setIfInBounds (wrap + 1) (#[.top, .top], .top)
  let free := free.setIfInBounds (wrap + 2) (#[], .top)
  { syms := { free, comm, ac }, wrap, freeOk := ok 2 wrap, commOk := ok 3 1, acOk := ok 4 ac0.size }

/-- The ranks of the request (rows 0 to 6) on the layout. -/
def rankTable (lay : Layout) (w : Array (Array UInt64)) : RankTable where
  free := (Array.range (lay.wrap + 3)).map fun i =>
    if i < lay.wrap then word w 0 i else word w 6 (i - lay.wrap)
  comm := (w.getD 1 #[]).map (·.toNat)
  ac := (w.getD 2 #[]).map (·.toNat)
  atom := (w.getD 3 #[]).map (·.toNat)
  varSym := (w.getD 4 #[]).map (·.toNat)
  sortIndex := (w.getD 5 #[]).map (·.toNat)

/-- Bound on identifiers of variables and on the number of variables of a
variant: their codes have to stay below the names the narrowing gives the
variant's variables (`narrowName`). -/
def idLimit : Nat := 1 <<< 40

section
variable (lay : Layout)

/-- The fact wrapper of the arguments. -/
def wrapArgs (args : List (D lay.syms)) : D lay.syms :=
  .free lay.wrap [args.foldr (fun a rest => .free (lay.wrap + 1) [a, rest]) (.free (lay.wrap + 2) [])]

/-- The dag of a row from the dags of the earlier rows. A variable `x<id>` of
sort code `c` is the slot `8 * id + c` until the root is numbered. -/
def decodeRow (done : Array (D lay.syms)) (row : Array UInt64) : Option (D lay.syms) := do
  let child := fun (r : UInt64) => done[r.toNat]?
  match row.toList with
  | [0, id, c] => if c ≤ 4 && id.toNat < idLimit then some (.var (8 * id.toNat + c.toNat)) else none
  | [1, k, c] => if c ≤ 4 then some (.atom (atomOf k.toNat c.toNat)) else none
  | 2 :: id :: cs =>
    let f := id.toNat
    guard (lay.freeOk.getD f false && cs.length == (lay.syms.free.getD f (#[], .msg)).1.size)
    return .free f (← cs.mapM child)
  | [3, id, a, b] => do
    guard (lay.commOk.getD id.toNat false)
    return .comm id.toNat (← child a) (← child b)
  | 4 :: id :: cs => do
    guard (lay.acOk.getD id.toNat false && cs.length ≥ 2)
    return .ac id.toNat (← cs.mapM child)
  | 5 :: cs => return wrapArgs lay (← cs.mapM child)
  | _ => none

/-- The dags of the rows, `none` for a malformed row. -/
def decodeRows (rows : Array (Array UInt64)) : Option (Array (D lay.syms)) :=
  rows.foldlM (fun done row => (decodeRow lay done row).map done.push) #[]

/-- A root's variables numbered from 0 by first occurrence: the dag, and the
sort and name code of each slot. -/
def numbered (roots : List (D lay.syms)) : List (D lay.syms) × Array SortId × Array Nat :=
  let vs := roots.foldl dfsVars #[]
  let slotOf : Std.HashMap Nat Nat := vs.zipIdx.foldl (fun m (v, j) => m.insert v j) {}
  (roots.map (rename (slotOf.getD · 0)), vs.map (fun v => (sortOfCode (v % 8)).getD .msg), vs.map (· / 8))

end

end TamarinAlgebra.MaudeVariantsExport
