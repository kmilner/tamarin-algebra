import TamarinAlgebra.Maude.Unify.MaudeUnifyAlgorithm
import TamarinAlgebra.Maude.Unify.MaudeUnifyBasisFast

/-!
# Maude's Diophantine basis over the coefficients that are not zero

The systems of Maude's AC unification are sparse: an equation has a
coefficient for a few of the subterms only, and a subterm occurs in a few of
the equations. The search of `Dioph.basis` reads the whole coefficient matrix
at every step: `issue` goes through every coordinate of every equation, and
then `hopeful` and `movable` once more through the coordinates of the
equation it found; every child of a state costs a scalar product over every
equation.

`basisS` is the same search with each equation and each column listed once,
before the search starts, by the entries that are not zero (`Sparse`). An
equation is tallied in one pass over its entries, which gives what `issue`,
`hopeful` and `movable` give, and a scalar product is a pass over the entries
of a column. It is proved equal to `Dioph.basis` (`basisS_eq`).

`acStates` hands each selection of the basis on as lists, which `witnesses`
and `assign` index once per subterm; `fromSelection` reads the selection's
vectors as arrays instead (`fromSelection_eq`). `unifyS` is the port of
Maude's unification with both, proved equal to `unify` (`unifyS_eq`); the
export's code calls it (`MaudeUnifyExport.answerFast`).
-/
namespace TamarinAlgebra.MaudeUnify.Dioph
open ACBasis.Hilbert

variable {n m : Nat}

/-- The coordinates with a coefficient that is not zero in equation `r`, with
the coefficient, in order. -/
def entries (cols : Vector (Vector Int m) n) (r : Fin m) : List (Fin n × Int) :=
  (List.finRange n).filterMap fun j => if cols[j][r] = 0 then none else some (j, cols[j][r])

/-- The equations in which coordinate `i` has a coefficient that is not zero,
with the coefficient, in order. -/
def column (cols : Vector (Vector Int m) n) (i : Fin n) : List (Fin m × Int) :=
  (List.finRange m).filterMap fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])

/-- A list of the indices that satisfy a test, with a value, by a loop without
the list of all indices. -/
@[inline] def collectFin {α : Type} (k : Nat) (f : Fin k → Option α) : List α :=
  Fin.foldr k (fun i acc => match f i with | some a => a :: acc | none => acc) []

theorem collectFin_eq {α : Type} (k : Nat) (f : Fin k → Option α) :
    collectFin k f = (List.finRange k).filterMap f := by
  unfold collectFin
  rw [Fin.foldr_eq_finRange_foldr]
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, List.filterMap_cons]; cases f i <;> rfl

/-- `entries` by `collectFin`. -/
def entriesFast (cols : Vector (Vector Int m) n) (r : Fin m) : List (Fin n × Int) :=
  collectFin n fun j => if cols[j][r] = 0 then none else some (j, cols[j][r])

@[csimp] theorem entries_eq_entriesFast : @entries = @entriesFast := by
  funext n m cols r
  rw [entries, entriesFast, collectFin_eq]

/-- `column` by `collectFin`. -/
def columnFast (cols : Vector (Vector Int m) n) (i : Fin n) : List (Fin m × Int) :=
  collectFin m fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])

@[csimp] theorem column_eq_columnFast : @column = @columnFast := by
  funext n m cols i
  rw [column, columnFast, collectFin_eq]

/-- A system listed by its entries that are not zero, once per search. -/
structure Sparse (cols : Vector (Vector Int m) n) where
  rows : Vector (List (Fin n × Int)) m
  rows_eq : ∀ r : Fin m, rows[r] = entries cols r
  colz : Vector (List (Fin m × Int)) n
  colz_eq : ∀ i : Fin n, colz[i] = column cols i
  eqs : List (Fin m)
  eqs_eq : eqs = List.finRange m
  coords : List (Fin n)
  coords_eq : coords = List.finRange n

/-- The sparse form of a system. -/
def Sparse.of (cols : Vector (Vector Int m) n) : Sparse cols :=
  ⟨Vector.ofFn (entries cols), fun r => by simp, Vector.ofFn (column cols), fun i => by simp,
    List.finRange m, rfl, List.finRange n, rfl⟩

/-- `le` over the listed coordinates, stopping at the first where `g` is above `p`. -/
def leL (coords : List (Fin n)) (g p : Vector Nat n) : Bool := coords.all fun i => decide (g[i] ≤ p[i])

/-- `minimal` by `leL`. -/
def minimalL (coords : List (Fin n)) (found : List (Vector Nat n)) (p : Vector Nat n) : Bool :=
  found.all fun g => !leL coords g p

theorem minimalL_eq {cols : Vector (Vector Int m) n} (sp : Sparse cols) (found : List (Vector Nat n))
    (p : Vector Nat n) : minimalL sp.coords found p = minimal found p := by
  have same : ∀ g, leL sp.coords g p = le g p := fun g => by
    rw [leL, sp.coords_eq, le_eq_leFast, leFast, allFin_eq]
  simp only [minimalL, minimal, same]

/-! ### Equations -/

/-- One pass over the entries of an equation whose residue is `d`: how many
coordinates can still move it, whether one of them moves it towards zero, and
the first of them, added to `acc`. -/
def tallyS (σ : State n m) (d : Int) :
    List (Fin n × Int) → Nat × Bool × Option (Fin n) → Nat × Bool × Option (Fin n)
  | [], acc => acc
  | (j, c) :: rest, acc =>
    tallyS σ d rest (if σ.frozen[j] then acc else
      (acc.1 + 1, acc.2.1 || decide (d * c < 0), if acc.1 = 0 then some j else acc.2.2))

/-- `tallyS` with the tally in three arguments, so that no tuple is built per
entry. -/
def tallyArgs (σ : State n m) (d : Int) :
    List (Fin n × Int) → Nat → Bool → Option (Fin n) → Nat × Bool × Option (Fin n)
  | [], k, b, last => (k, b, last)
  | (j, c) :: rest, k, b, last =>
    if σ.frozen[j] then tallyArgs σ d rest k b last
    else tallyArgs σ d rest (k + 1) (b || decide (d * c < 0)) (if k = 0 then some j else last)

/-- `tallyS` by `tallyArgs`. -/
@[inline] def tallyFast (σ : State n m) (d : Int) (l : List (Fin n × Int))
    (acc : Nat × Bool × Option (Fin n)) : Nat × Bool × Option (Fin n) :=
  tallyArgs σ d l acc.1 acc.2.1 acc.2.2

@[csimp] theorem tallyS_eq_tallyFast : @tallyS = @tallyFast := by
  funext n m σ d l acc
  unfold tallyFast
  induction l generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨j, c⟩ := e
    rw [tallyS, tallyArgs, ih]
    cases σ.frozen[j] <;> rfl

theorem tallyS_filterMap (cols : Vector (Vector Int m) n) (σ : State n m) (r : Fin m) (d : Int) :
    ∀ (l : List (Fin n)) (k : Nat) (b : Bool) (last : Option (Fin n)),
      tallyS σ d (l.filterMap fun j => if cols[j][r] = 0 then none else some (j, cols[j][r])) (k, b, last) =
        let M := l.filter fun j => !σ.frozen[j] && cols[j][r] != 0
        (k + M.length, b || M.any (fun j => decide (d * cols[j][r] < 0)),
          if k = 0 then M.head?.or last else last)
  | [], k, b, last => by simp [tallyS]
  | j :: l, k, b, last => by
    by_cases zero : cols[j][r] = 0
    · have skip : (!σ.frozen[j] && cols[j][r] != 0) = false := by rw [zero]; simp
      rw [List.filterMap_cons, ite_eq_left zero, tallyS_filterMap cols σ r d l, List.filter_cons, skip]
      rfl
    · rw [List.filterMap_cons, ite_eq_right zero, tallyS, tallyS_filterMap cols σ r d l]
      cases fz : σ.frozen[j] with
      | true =>
        have skip : (!σ.frozen[j] && cols[j][r] != 0) = false := by simp [fz]
        rw [ite_eq_left rfl, List.filter_cons, skip]
        rfl
      | false =>
        have keep : (!σ.frozen[j] && cols[j][r] != 0) = true := by
          rw [fz, Bool.not_false, Bool.true_and, bne_iff_ne]; exact zero
        rw [ite_eq_right Bool.false_ne_true, List.filter_cons, keep, ite_eq_left rfl]
        simp only [List.length_cons, List.any_cons, List.head?_cons]
        refine Prod.ext (by simp only; omega) (Prod.ext (by simp only [Bool.or_assoc]) ?_)
        simp only [Nat.add_one_ne_zero, ite_false]
        by_cases k0 : k = 0 <;> simp [k0]

/-- What `tallyS` makes of equation `r`: the number of coordinates that can
still move it, whether it is `hopeful`, and the first coordinate that can
move it. -/
theorem tallyS_eq (cols : Vector (Vector Int m) n) (sp : Sparse cols) (σ : State n m) (r : Fin m) :
    tallyS σ σ.residue[r] sp.rows[r] (0, σ.residue[r] == 0, none) =
      ((movable cols σ r).length, hopeful cols σ r, (movable cols σ r).head?) := by
  rw [sp.rows_eq, entries, tallyS_filterMap]
  simp [movable, hopeful]

/-- `issue`, with the tallyS of the equation it finds. -/
def issueS {cols : Vector (Vector Int m) n} (sp : Sparse cols) (σ : State n m) :
    Option (Fin m × Nat × Bool × Option (Fin n)) :=
  sp.eqs.findSome? fun r =>
    let t := tallyS σ σ.residue[r] sp.rows[r] (0, σ.residue[r] == 0, none)
    if !t.2.1 || t.1 == 1 then some (r, t) else none

private theorem findSome?_pair {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ l : List α, l.findSome? (fun a => if p a then some (a, f a) else none) = (l.find? p).map fun a => (a, f a)
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons, List.find?_cons]
    cases p a <;> simp [findSome?_pair p f l]

theorem issueS_eq (cols : Vector (Vector Int m) n) (sp : Sparse cols) (σ : State n m) :
    issueS sp σ = (issue cols σ).map fun r =>
      (r, (movable cols σ r).length, hopeful cols σ r, (movable cols σ r).head?) := by
  unfold issueS issue
  simp only [tallyS_eq, sp.eqs_eq]
  exact findSome?_pair _ _ _

/-- `issueS` by a loop over the equations. -/
def issueLoop {cols : Vector (Vector Int m) n} (sp : Sparse cols) (σ : State n m) :
    List (Fin m) → Option (Fin m × Nat × Bool × Option (Fin n))
  | [] => none
  | r :: rs =>
    let t := tallyS σ σ.residue[r] sp.rows[r] (0, σ.residue[r] == 0, none)
    if !t.2.1 || t.1 == 1 then some (r, t) else issueLoop sp σ rs

/-- `issueS` by `issueLoop`. -/
@[inline] def issueFastS {cols : Vector (Vector Int m) n} (sp : Sparse cols) (σ : State n m) :
    Option (Fin m × Nat × Bool × Option (Fin n)) :=
  issueLoop sp σ sp.eqs

@[csimp] theorem issueS_eq_issueFastS : @issueS = @issueFastS := by
  funext n m cols sp σ
  unfold issueS issueFastS
  generalize sp.eqs = l
  induction l with
  | nil => rfl
  | cons r rs ih =>
    rw [List.findSome?_cons, issueLoop, ← ih]
    dsimp only
    cases (!(tallyS σ σ.residue[r] sp.rows[r] (0, σ.residue[r] == 0, none)).2.1 ||
      (tallyS σ σ.residue[r] sp.rows[r] (0, σ.residue[r] == 0, none)).1 == 1) <;> rfl

/-- `check`, with the equations tallied by `issueS`. -/
def checkS {cols : Vector (Vector Int m) n} (sp : Sparse cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) : Nat → State n m → Verdict n m
  | 0, σ => .open σ
  | k + 1, σ =>
    match issueS sp σ with
    | none => .open σ
    | some (r, count, ok, last) =>
      if !ok then .dead else
      match count, last with
      | 1, some j =>
        let d := σ.residue[r]
        let c := cols[j][r]
        if d = 0 then checkS sp upper found k { σ with frozen := σ.frozen.set j true }
        else if d % c = 0 then
          let delta := -d / c
          let p := σ.point.set j (σ.point[j] + delta.toNat)
          if fits upper[j] p[j] && minimalL sp.coords found p then
            .forced ⟨p, shiftBy (delta.toNat : Int) σ.residue cols[j], σ.frozen.set j true⟩
          else .dead
        else .dead
      | _, _ => .open σ

theorem checkS_eq (cols : Vector (Vector Int m) n) (sp : Sparse cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (k : Nat) (σ : State n m) :
    checkS sp upper found k σ = check cols upper found k σ := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    rw [checkS, check, issueS_eq]
    cases issue cols σ with
    | none => rfl
    | some r =>
      simp only [Option.map_some]
      cases hopeful cols σ r with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases movable cols σ r with _ | ⟨j, _ | ⟨j', rest⟩⟩
        · rfl
        · simp only [List.length_singleton, List.head?_cons, ih, minimalL_eq]
        · simp only [List.length_cons, List.head?_cons]

/-! ### Children -/

/-- `scalar res cols[i]` over the entries of column `i`, added to `acc`. -/
def scalarS (res : Vector Int m) : List (Fin m × Int) → Int → Int
  | [], acc => acc
  | (r, c) :: rest, acc => scalarS res rest (acc + res[r] * c)

theorem scalarS_filterMap (cols : Vector (Vector Int m) n) (res : Vector Int m) (i : Fin n) :
    ∀ (l : List (Fin m)) (acc : Int),
      scalarS res (l.filterMap fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])) acc =
        l.foldl (fun acc r => acc + res[r] * cols[i][r]) acc
  | [], acc => rfl
  | r :: l, acc => by
    rw [List.filterMap_cons, List.foldl_cons]
    by_cases zero : cols[i][r] = 0
    · rw [ite_eq_left zero, scalarS_filterMap cols res i l, zero, Int.mul_zero, Int.add_zero]
    · rw [ite_eq_right zero, scalarS, scalarS_filterMap cols res i l]

theorem scalarS_eq (cols : Vector (Vector Int m) n) (sp : Sparse cols) (res : Vector Int m) (i : Fin n) :
    scalarS res sp.colz[i] 0 = scalar res cols[i] := by
  rw [sp.colz_eq, column, scalarS_filterMap, scalar, isum, Fin.foldl_eq_finRange_foldl]

/-- `kids`, with the scalar products taken over the columns' entries. -/
def kidsS {cols : Vector (Vector Int m) n} (sp : Sparse cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (σ : State n m) : List (Fin n) → Vector Bool n → List (State n m)
  | [], _ => []
  | i :: is, fz =>
    if fz[i] = false ∧ scalarS σ.residue sp.colz[i] 0 < 0 then
      let rest := kidsS sp upper found σ is (fz.set i true)
      let p := bump σ.point i
      if minimalL sp.coords found p then
        ⟨p, shift σ.residue cols[i], if upper[i] = some p[i] then fz.set i true else fz⟩ :: rest
      else rest
    else kidsS sp upper found σ is fz

theorem kidsS_eq (cols : Vector (Vector Int m) n) (sp : Sparse cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (σ : State n m) :
    ∀ (is : List (Fin n)) (fz : Vector Bool n), kidsS sp upper found σ is fz = kids cols upper found σ is fz
  | [], _ => rfl
  | i :: is, fz => by
    rw [kidsS, kids, scalarS_eq, kidsS_eq cols sp upper found σ is, kidsS_eq cols sp upper found σ is]
    simp only [minimalL_eq]

/-! ### The search -/

/-- `search` with `checkS` and `kidsS`. -/
def searchS [Interrupt] {cols : Vector (Vector Int m) n} (sp : Sparse cols) (upper : Vector (Option Nat) n) :
    Nat → List (State n m) → List (Vector Nat n) → Option (List (Vector Nat n))
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, σ :: stack, found =>
    if decide (∀ r : Fin m, σ.residue[r] = 0) then searchS sp upper fuel stack (σ.point :: found)
    else match checkS sp upper found (n + 1) σ with
      | .dead => searchS sp upper fuel stack found
      | .forced τ => searchS sp upper fuel (τ :: stack) found
      | .open τ => searchS sp upper fuel ((kidsS sp upper found τ sp.coords τ.frozen).reverse ++ stack) found

/-- `searchS` as it is compiled: every step asks first, and a search told to
stop reports an exhausted budget. -/
private def searchSAsking [Interrupt] {cols : Vector (Vector Int m) n} (sp : Sparse cols)
    (upper : Vector (Option Nat) n) :
    Nat → List (State n m) → List (Vector Nat n) → Option (List (Vector Nat n))
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, σ :: stack, found =>
    if Interrupt.poll () then none else
    if decide (∀ r : Fin m, σ.residue[r] = 0) then searchSAsking sp upper fuel stack (σ.point :: found)
    else match checkS sp upper found (n + 1) σ with
      | .dead => searchSAsking sp upper fuel stack found
      | .forced τ => searchSAsking sp upper fuel (τ :: stack) found
      | .open τ =>
        searchSAsking sp upper fuel ((kidsS sp upper found τ sp.coords τ.frozen).reverse ++ stack) found

@[csimp] private theorem searchS_eq_asking : @searchS = @searchSAsking := by
  funext n m i cols sp upper fuel stack found
  induction fuel generalizing stack found with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons σ stack =>
      simp only [searchS, searchSAsking, Interrupt.quiet, Bool.false_eq_true, ite_false]
      split <;> (try split) <;> simp only [ih]

theorem searchS_eq [Interrupt] (cols : Vector (Vector Int m) n) (sp : Sparse cols) (upper : Vector (Option Nat) n)
    (fuel : Nat) (stack : List (State n m)) (found : List (Vector Nat n)) :
    searchS sp upper fuel stack found = search cols upper fuel stack found := by
  induction fuel generalizing stack found with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons σ stack =>
      rw [searchS, search, checkS_eq]
      split
      · exact ih _ _
      · cases check cols upper found (n + 1) σ with
        | dead => exact ih _ _
        | forced τ => exact ih _ _
        | «open» τ => dsimp only; rw [kidsS_eq, sp.coords_eq]; exact ih _ _

/-- `basis` by `searchS`. -/
def basisS [Interrupt] (cols : Vector (Vector Int m) n) (upper : Vector (Option Nat) n) (fuel : Nat) :
    Option (List (Vector Nat n)) :=
  (searchS (Sparse.of cols) upper fuel (first cols upper) []).map List.reverse

theorem basisS_eq : @basisS = @basis := by
  funext n m i cols upper fuel
  rw [basisS, basis, searchS_eq]

/-- The compiled code runs `basisF` (`TamarinAlgebra.Maude.Unify.MaudeUnifyBasisFast`). -/
@[csimp] theorem basisS_eq_basisF : @basisS = @basisF := by
  rw [basisS_eq, basisF_eq]

end TamarinAlgebra.MaudeUnify.Dioph

namespace TamarinAlgebra.MaudeUnify

variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
variable (r : Ranks s)

/-! ### Selections as arrays

A selection's elements are vectors; `acStates` hands them on as lists, which
`witnesses` and `assign` index once per subterm. The functions below read
the same elements as arrays. -/

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem getD_toList (a : Array Nat) (i : Nat) : a.toList.getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
/-- `othersZero` over arrays. -/
def othersZeroA (j i : Nat) : List (Array Nat) → Nat → Bool
  | [], _ => true
  | e :: rest, k => (decide (k = j) || decide (e.getD i 0 = 0)) && othersZeroA j i rest (k + 1)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem othersZeroA_eq (j i : Nat) : ∀ (l : List (Array Nat)) (k : Nat),
    othersZeroA j i l k = othersZero j i (l.map Array.toList) k
  | [], _ => rfl
  | e :: rest, k => by rw [othersZeroA, List.map_cons, othersZero, getD_toList, othersZeroA_eq j i rest]

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
/-- `findReuse` over arrays. -/
def findReuseA (e : Array Nat) (sel : List (Array Nat)) (j : Nat) : List (Dag s) → Nat → Option (Dag s × Nat)
  | [], _ => none
  | t :: ts, i =>
    if (decide (e.getD i 0 = 1) && isVarD t && othersZeroA j i sel 0) then some (t, i)
    else findReuseA e sel j ts (i + 1)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem findReuseA_eq (e : Array Nat) (sel : List (Array Nat)) (j : Nat) : ∀ (subs : List (Dag s)) (i : Nat),
    findReuseA e sel j subs i = findReuse e.toList (sel.map Array.toList) j subs i
  | [], _ => rfl
  | t :: ts, i => by
    rw [findReuseA, findReuse, getD_toList, othersZeroA_eq, findReuseA_eq e sel j ts (i + 1)]

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
/-- `witnesses` over arrays. -/
def witnessesA (subs : List (Dag s)) (sel : List (Array Nat)) :
    List (Array Nat) → Nat → St s → St s × List (Dag s) × List Nat
  | [], _, st => (st, [], [])
  | e :: rest, j, st =>
    let reuse := findReuseA e sel j subs 0
    let (st, w, used) : St s × Dag s × List Nat := match reuse with
      | some (t, i) => (st, t, [i])
      | none => let (st, v) := st.fresh; (st, .var v, [])
    let (st, ws, us) := witnessesA subs sel rest (j + 1) st
    (st, w :: ws, used ++ us)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem witnessesA_eq (subs : List (Dag s)) (sel : List (Array Nat)) : ∀ (todo : List (Array Nat)) (j : Nat) (st : St s),
    witnessesA subs sel todo j st = witnesses subs (sel.map Array.toList) (todo.map Array.toList) j st
  | [], _, _ => by rw [witnesses_eq_witnessesFast]; rfl
  | e :: rest, j, st => by
    have ih : ∀ j st, witnessesA subs sel rest j st =
        witnessesFast subs (sel.map Array.toList) (rest.map Array.toList) j st := fun j st => by
      rw [witnessesA_eq subs sel rest, witnesses_eq_witnessesFast]
    rw [witnesses_eq_witnessesFast, witnessesA, List.map_cons, witnessesFast, findReuseA_eq]
    simp only [ih]
    rfl

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
/-- `picksAt` over arrays. -/
def picksAtA (i : Nat) : List (Array Nat) → List (Dag s) → List (Dag s × Nat)
  | e :: es, w :: ws => let c := e.getD i 0; if 0 < c then (w, c) :: picksAtA i es ws else picksAtA i es ws
  | _, _ => []

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem picksAtA_eq (i : Nat) : ∀ (sel : List (Array Nat)) (ws : List (Dag s)),
    picksAtA i sel ws = picksAt i (sel.map Array.toList) ws
  | [], _ => rfl
  | _ :: _, [] => rfl
  | e :: es, w :: ws => by rw [picksAtA, List.map_cons, picksAt, getD_toList, picksAtA_eq i es ws]

/-- `assign` over arrays. -/
def assignA (st : St s) (f : s.ACSym) (sel : List (Array Nat)) (ws : List (Dag s)) (i : Nat) : Dag s × Bool :=
  let picks := picksAtA i sel ws
  match picks with
  | [(w, 1)] => (w, false)
  | _ => (.ac f (normPicks r st.sortOf f picks), true)

theorem assignA_eq (st : St s) (f : s.ACSym) (sel : List (Array Nat)) (ws : List (Dag s)) (i : Nat) :
    assignA r st f sel ws i = assign r st f (sel.map Array.toList) ws i := by
  rw [assign_eq_assignFast, assignA, assignFast, picksAtA_eq]
  rfl

/-- `buildFrom` with `assignA`. -/
def buildFromA (k : Nat) (f : s.ACSym) (sel : List (Array Nat)) (ws : List (Dag s)) (reused : List Nat) :
    St s → List (Dag s × Nat) → Res (St s)
  | st, [] => .ok st
  | st, (t, i) :: rest =>
    if i ∈ reused then buildFromA k f sel ws reused st rest else
    let (d, inTheory) := assignA r st f sel ws i
    let next : Res (St s) := match t with
      | .var x =>
        let rv := st.lastVar x
        if (st.value rv).isNone && inTheory then .ok (st.bind rv (some d)) else csf r k st t d
      | _ => csf r k st t d
    next.bind fun st => buildFromA k f sel ws reused st rest

theorem buildFromA_eq (k : Nat) (f : s.ACSym) (sel : List (Array Nat)) (ws : List (Dag s)) (reused : List Nat) :
    ∀ (st : St s) (l : List (Dag s × Nat)),
      buildFromA r k f sel ws reused st l = buildFrom r k f (sel.map Array.toList) ws reused st l
  | _, [] => rfl
  | st, (t, i) :: rest => by
    rw [buildFromA, buildFrom, assignA_eq]
    have step : ∀ st, buildFromA r k f sel ws reused st rest =
        buildFrom r k f (sel.map Array.toList) ws reused st rest := fun st => buildFromA_eq k f sel ws reused st rest
    simp only [step]
    rfl

/-- The states that one selection of the basis gives (the body of `acStates`'s
loop), with the selection read as arrays. -/
def fromSelection [Interrupt] {n : Nat} (k : Nat) (f : s.ACSym) (subs : List (Dag s)) (st : St s)
    (S : List (Select.Elem n)) : Res (List (St s)) :=
  let sel := S.map (·.vec.toArray)
  let (st, ws, reused) := witnessesA subs sel sel 0 st
  (buildFromA r k f sel ws reused st subs.zipIdx).map fun st => [st]

theorem fromSelection_eq [Interrupt] {n : Nat} (k : Nat) (f : s.ACSym) (subs : List (Dag s)) (st : St s)
    (S : List (Select.Elem n)) :
    fromSelection r k f subs st S =
      (let sel := S.map (·.vec.toList)
       let (st, ws, reused) := witnesses subs sel sel 0 st
       (buildFrom r k f sel ws reused st subs.zipIdx).map fun st => [st]) := by
  have lists : (S.map (·.vec.toArray)).map Array.toList = S.map (·.vec.toList) := by
    rw [List.map_map]; rfl
  simp only [fromSelection, witnessesA_eq, buildFromA_eq, lists]

theorem fromSelection_fun [Interrupt] {n : Nat} (k : Nat) (f : s.ACSym) (subs : List (Dag s)) (st : St s) :
    fromSelection (n := n) r k f subs st = fun S =>
      (let sel := S.map (·.vec.toList)
       let (st, ws, reused) := witnesses subs sel sel 0 st
       (buildFrom r k f sel ws reused st subs.zipIdx).map fun st => [st]) :=
  funext (fromSelection_eq r k f subs st)

/-- `acStates` with `Dioph.basisS`. -/
def acStatesS [Interrupt] (k : Nat) (st : St s) (f : s.ACSym) (unifs : List (Dag s × Dag s)) :
    Res (List (St s)) :=
  let (subs, rows) := unifs.foldl (fun (acc : List (Dag s) × List (List Int)) (l, rt) =>
    addUnif st f acc.1 acc.2 l rt) ([], [])
  if rows.isEmpty then .ok [st] else
  let (st, subs, rows) := unsolve f st.vals.size st subs rows
  let n := subs.length
  let cls := subs.map (classify st f)
  let upper : Vector (Option Nat) n := Vector.ofFn fun i => (cls.getD i (none, none)).1
  let stable := cls.map (·.2)
  match Dioph.basisS (colsOf n rows) upper basisFuel with
  | none => .gaveUp
  | some sols =>
    let basis := basisList stable sols
    Res.concatMap (fromSelection r k f subs st) (Select.all upper basis)

theorem acStatesS_eq [Interrupt] : @acStatesS s _ _ _ _ r _ = @acStates s _ _ _ _ r _ := by
  funext k st f unifs
  unfold acStatesS
  rw [Dioph.basisS_eq]
  simp only [fromSelection_fun]
  rfl

/-- `run` with `acStatesS`. -/
def runS [Interrupt] : Nat → St s → Res (List (St s))
  | 0, _ => .gaveUp
  | k + 1, st =>
    match chooseTheory st with
    | none => .ok [st]
    | some th =>
      let unifs := (st.pending.filter fun p => p.th.beq th).map fun p => (p.lhs, p.rhs)
      let st' := { st with pending := st.pending.filter fun p => !p.th.beq th }
      let states := match th with
        | .ac f => acStatesS r k st' f unifs
        | .comm _ => commStates r k st' unifs
      states.bind (Res.concatMap (runS k))

theorem runS_eq [Interrupt] (k : Nat) (st : St s) : runS r k st = run r k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    have step : runS r k = run r k := funext ih
    rw [runS, run, step, acStatesS_eq]
    rfl

/-- `unify` with `runS`. -/
def unifyS [Interrupt] (k : Nat) (sorts : List SortId) (eqs : List (Dag s × Dag s)) : Res (List (Answer s)) :=
  match solveAll r k (start sorts) eqs with
  | .gaveUp => .gaveUp
  | .fail => .ok []
  | .ok st =>
    (runS r k st).bind (Res.concatMap fun st =>
      (finish r k sorts.length st).map fun a => a.toList)

theorem unifyS_eq [Interrupt] (k : Nat) (sorts : List SortId) (eqs : List (Dag s × Dag s)) :
    unifyS r k sorts eqs = unify r k sorts eqs := by
  rw [unifyS, unify]
  cases solveAll r k (start sorts) eqs <;> simp only [runS_eq]

end TamarinAlgebra.MaudeUnify
