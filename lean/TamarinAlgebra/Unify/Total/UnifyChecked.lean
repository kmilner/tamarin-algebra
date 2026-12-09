import TamarinAlgebra.Unify.Total.UnifyFamilyCheck
import Std.Data.HashMap

/-!
# The total unifier and the check of a proposed family, in one run

`UnifyFamilyCheck.run` lists the family `P` of the total unifier to check a
proposed family against it, the family `TotalUnifyWire.run` replies. A caller
that asks for both reply and check runs the unifier twice. `run` here runs it
once and replies the check's verdict row followed by the unifier's reply
(`run_eq`): the check's reply is one row.

The check here orders its search by hints of its own, read off the two
families' rows (`hints`). Hints change no verdict of the check
(`check_hints`), so `run_eq` states the check with no hints.
-/
namespace TamarinAlgebra.UnifyChecked
open TotalUnifyWire UnifyFamilyCheck

variable {d : Dictionary}

/-! ## Hints -/

/-- The keys of a member read so far: the identifiers of the variables it
names, numbered in the order they first occur, its rows behind their lengths
with each variable written as its number, and as `0`. -/
structure Keys where
  seen : Std.HashMap UInt64 UInt64 := {}
  renamed : Array UInt64 := #[]
  shape : Array UInt64 := #[]

/-- Add a binding row `[id, sort, tokens…]` to the keys of its member. A
variable token is `0, id, sort`. -/
def Keys.add (k : Keys) (r : Array UInt64) : Keys :=
  let k := { k with renamed := k.renamed.push r.size.toUInt64, shape := k.shape.push r.size.toUInt64 }
  (List.range r.size).foldl (init := k) fun k i =>
    let w := r[i]!
    if 2 ≤ i && (i - 2) % 3 == 1 && r[i - 1]! == 0 then
      match k.seen[w]? with
      | some n => { k with renamed := k.renamed.push n, shape := k.shape.push 0 }
      | none =>
        let n := k.seen.size.toUInt64
        { seen := k.seen.insert w n, renamed := k.renamed.push n, shape := k.shape.push 0 }
    else { k with renamed := k.renamed.push w, shape := k.shape.push w }

/-- The keys of the members of rows that are, member by member, an empty row
and then binding rows. -/
def keys (rows : Array (Array UInt64)) : Array Keys :=
  rows.foldl (init := #[]) fun acc r =>
    if r.isEmpty then acc.push {} else acc.modify (acc.size - 1) (·.add r)

/-- Hints for the check of the family of rows `rows` given the reply `reply`
of the total unifier: for each member of its family, a proposed member with
the same rows up to the numbering of their variables, the one at the same
place first, else one of the same shape, the one at the same place first,
else the one at the same place. -/
def hints (reply rows : Array (Array UInt64)) : Array UInt64 :=
  let proposed := keys rows
  let index (key : Keys → Array UInt64) : Std.HashMap (Array UInt64) Nat :=
    proposed.zipIdx.foldl (init := {}) fun m (k, j) => m.insertIfNew (key k) j
  let byRows := index (·.renamed)
  let byShape := index (·.shape)
  (keys (reply.extract 1)).mapIdx fun j k =>
    let at? := proposed[j]?
    let hint :=
      if at?.map (·.renamed) == some k.renamed then j
      else match byRows[k.renamed]? with
        | some i => i
        | none => if at?.map (·.shape) == some k.shape then j else byShape.getD k.shape j
    hint.toUInt64

/-! ## Hints change no verdict -/

variable [Interrupt]

theorem covered_hint (vs : List Variable) (cs : List (Substitution d.sig)) (hint : Option UInt64)
    (π : Substitution d.sig) : covered vs cs hint π = covered vs cs none π := by
  unfold covered
  split
  · next c hc =>
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp hc
    cases h : instanceOf vs c π
    · simp
    · have : cs.any (fun c => instanceOf vs c π) = true :=
        List.any_eq_true.mpr ⟨c, List.mem_of_getElem? hk, h⟩
      simp [this]
  · simp

theorem uncovered_hints (vs : List Variable) (cs : List (Substitution d.sig)) (hs : Array UInt64) :
    ∀ (j : Nat) (ps : List (Substitution d.sig)), uncovered vs cs hs j ps = uncovered vs cs #[] j ps
  | _, [] => rfl
  | j, π :: rest => by
    simp only [uncovered, covered_hint vs cs hs[j]? π, covered_hint vs cs (#[] : Array UInt64)[j]? π,
      uncovered_hints vs cs hs (j + 1) rest]

/-- `UnifyFamilyCheck.check` against the family `ps` in place of the total
unifier's. -/
def checkWith (p : Problem d.sig) (rows : Array (Array UInt64)) (hs : Array UInt64)
    (ps : List (Substitution d.sig)) : Array (Array UInt64) :=
  match readFamily d rows.toList with
  | none => #[#[0]]
  | some ms =>
    let vs := order p ms
    if !(goodOrder p vs) then refuse 1 0
    else match badMember p vs 0 ms with
      | some (reason, index) => refuse reason index
      | none =>
        match uncovered vs (ms.map member) hs 0 ps with
        | some index => refuse 4 index
        | none => #[#[1]]

theorem checkWith_family (p : Problem d.sig) (rows : Array (Array UInt64)) (hs : Array UInt64) :
    checkWith p rows hs (family p) = check p rows hs := rfl

theorem checkWith_hints (p : Problem d.sig) (rows : Array (Array UInt64)) (hs : Array UInt64)
    (ps : List (Substitution d.sig)) : checkWith p rows hs ps = checkWith p rows #[] ps := by
  simp only [checkWith, uncovered_hints _ _ hs]

theorem check_hints (p : Problem d.sig) (rows : Array (Array UInt64)) (hs : Array UInt64) :
    check p rows hs = check p rows #[] := by
  rw [← checkWith_family, ← checkWith_family, checkWith_hints]

/-! ## The export -/

/-- The check's verdict row on the rows `rows`, then the reply of the total
unifier, from one run of the unifier. -/
def run (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64)
    (rows : Array (Array UInt64)) : Array (Array UInt64) :=
  match input decls nodes roots with
  | none => #[#[0], #[0]]
  | some ⟨_, p⟩ =>
    let ps := family p
    let reply := (pack p ps).getD #[#[0]]
    checkWith p rows (hints reply rows) ps ++ reply

theorem run_eq (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64)
    (rows : Array (Array UInt64)) :
    run decls nodes roots rows =
      UnifyFamilyCheck.run decls nodes roots rows #[] ++ TotalUnifyWire.run decls nodes roots := by
  rw [TotalUnifyWire.run_eq]
  unfold run UnifyFamilyCheck.run
  cases h : input decls nodes roots with
  | none => rfl
  | some dp =>
    obtain ⟨_, p⟩ := dp
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [checkWith_hints, checkWith_family]

end TamarinAlgebra.UnifyChecked
