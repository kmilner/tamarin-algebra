import Tamarin.MaudeUnifyDiophantine

/-!
# Maude's Diophantine basis with the frozen coordinates as a bit mask

`Dioph.basis` checks every equation of a state before expanding it: for each
equation it counts the coordinates that are not frozen and can still move it,
and asks whether one of them moves it towards zero. That is a pass over the
whole system per state, and each child of a state copies the frozen
coordinates as well as its point and residue.

`basisF` is the same search with the frozen coordinates of a state as the
bits of a number, and each equation's coordinates with a positive and with a
negative coefficient as two numbers computed once per search. An equation is
then checked by a few operations on numbers: the coordinates that can move
it are the bits of `(pos ||| neg) &&& live`, where `live` has the bits of the
coordinates that are not frozen; one of them moves it towards zero if the
bits of the right sign are not all zero; and there is a single one when that
number is a power of two, whose exponent is the coordinate. The children of
a state are put on the stack directly, in the order the reference puts them,
without a list to reverse. It is proved equal to `Dioph.basis` (`basisF_eq`).
-/
namespace Tamarin.MaudeUnify.Dioph
open ACBasis.Hilbert

variable {n m : Nat}

/-! ### Bit masks -/

/-- The mask of the indices below `k` that satisfy a test. -/
def maskOf (k : Nat) (f : Fin k → Bool) : Nat :=
  Fin.foldl k (fun acc j => if f j then acc ||| 2 ^ j.val else acc) 0

theorem testBit_maskOf (k : Nat) (f : Fin k → Bool) (i : Nat) :
    (maskOf k f).testBit i = (if h : i < k then f ⟨i, h⟩ else false) := by
  unfold maskOf
  rw [Fin.foldl_eq_finRange_foldl]
  have gen : ∀ (l : List (Fin k)) (acc : Nat),
      (l.foldl (fun acc j => if f j then acc ||| 2 ^ j.val else acc) acc).testBit i =
        (acc.testBit i || l.any fun j => decide (j.val = i) && f j) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.any_cons]
      cases hf : f j with
      | false => simp
      | true =>
        simp only [ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_true]
        cases acc.testBit i <;> simp
  rw [gen, Nat.zero_testBit, Bool.false_or]
  by_cases h : i < k
  · rw [dite_eq_left h]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨j, rfl, hj⟩; exact hj
    · intro hf; exact ⟨⟨i, h⟩, rfl, hf⟩
  · rw [dite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, iff_false, not_exists, not_and]
    intro j e
    exact absurd (e ▸ j.isLt) h

/-- `maskOf` with the powers of two read from a table. -/
def maskWith (k : Nat) (bits : Vector Nat k) (f : Fin k → Bool) : Nat :=
  Fin.foldl k (fun acc j => if f j then acc ||| bits[j] else acc) 0

theorem maskWith_eq (k : Nat) (bits : Vector Nat k) (hb : ∀ j : Fin k, bits[j] = 2 ^ j.val) (f : Fin k → Bool) :
    maskWith k bits f = maskOf k f := by
  unfold maskWith maskOf
  congr
  funext acc j
  rw [hb]

theorem ne_zero_iff_testBit (u : Nat) : u ≠ 0 ↔ ∃ i, u.testBit i = true := by
  constructor
  · exact Nat.exists_testBit_of_ne_zero
  · rintro ⟨i, hi⟩ rfl
    rw [Nat.zero_testBit] at hi
    cases hi

/-! ### The equations as masks -/

/-- The coordinates whose coefficient in equation `r` is positive. -/
def posMask (cols : Vector (Vector Int m) n) (r : Fin m) : Nat := maskOf n fun j => decide (0 < cols[j][r])

/-- The coordinates whose coefficient in equation `r` is negative. -/
def negMask (cols : Vector (Vector Int m) n) (r : Fin m) : Nat := maskOf n fun j => decide (cols[j][r] < 0)

/-- The entries of column `i` that are not zero, in order. -/
def colEntries (cols : Vector (Vector Int m) n) (i : Fin n) : List (Fin m × Int) :=
  (List.finRange m).filterMap fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])

/-- `scalar res cols[i]` over the entries of column `i`, added to `acc`. -/
def scalarE (res : Vector Int m) : List (Fin m × Int) → Int → Int
  | [], acc => acc
  | (r, c) :: rest, acc => scalarE res rest (acc + res[r] * c)

theorem scalarE_filterMap (cols : Vector (Vector Int m) n) (res : Vector Int m) (i : Fin n) :
    ∀ (l : List (Fin m)) (acc : Int),
      scalarE res (l.filterMap fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])) acc =
        l.foldl (fun acc r => acc + res[r] * cols[i][r]) acc
  | [], acc => rfl
  | r :: l, acc => by
    rw [List.filterMap_cons, List.foldl_cons]
    by_cases zero : cols[i][r] = 0
    · rw [ite_eq_left zero, scalarE_filterMap cols res i l, zero, Int.mul_zero, Int.add_zero]
    · rw [ite_eq_right zero, scalarE, scalarE_filterMap cols res i l]

theorem scalarE_eq (cols : Vector (Vector Int m) n) (res : Vector Int m) (i : Fin n) :
    scalarE res (colEntries cols i) 0 = scalar res cols[i] := by
  rw [colEntries, scalarE_filterMap, scalar, isum, Fin.foldl_eq_finRange_foldl]

/-- What the search reads from a system, computed once. -/
structure Tab (cols : Vector (Vector Int m) n) where
  bits : Vector Nat n
  bits_eq : ∀ j : Fin n, bits[j] = 2 ^ j.val
  pos : Vector Nat m
  pos_eq : ∀ r : Fin m, pos[r] = posMask cols r
  neg : Vector Nat m
  neg_eq : ∀ r : Fin m, neg[r] = negMask cols r
  colz : Vector (List (Fin m × Int)) n
  colz_eq : ∀ i : Fin n, colz[i] = colEntries cols i
  full : Nat
  full_eq : full = 2 ^ n - 1
  coords : List (Fin n)
  coords_eq : coords = List.finRange n
  eqs : List (Fin m)
  eqs_eq : eqs = List.finRange m

/-- The tables of a system. -/
def Tab.of (cols : Vector (Vector Int m) n) : Tab cols :=
  let bits : Vector Nat n := Vector.ofFn fun j => 2 ^ j.val
  have hb : ∀ j : Fin n, bits[j] = 2 ^ j.val := fun j => by simp [bits]
  ⟨bits, hb,
    Vector.ofFn fun r => maskWith n bits fun j => decide (0 < cols[j][r]),
    fun r => by simp [maskWith_eq n bits hb, posMask],
    Vector.ofFn fun r => maskWith n bits fun j => decide (cols[j][r] < 0),
    fun r => by simp [maskWith_eq n bits hb, negMask],
    Vector.ofFn (colEntries cols), fun i => by simp, 2 ^ n - 1, rfl, List.finRange n, rfl, List.finRange m, rfl⟩

/-- The coordinate whose bit is the only one of a mask, if it is one of the
`n` coordinates. -/
@[inline] def singleAt {cols : Vector (Vector Int m) n} (T : Tab cols) (u : Nat) : Option (Fin n) :=
  let k := u.log2
  if h : k < n then (if u == T.bits[k] then some ⟨k, h⟩ else none) else none

theorem singleAt_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (u : Nat) :
    singleAt T u = if h : u = 2 ^ u.log2 ∧ u.log2 < n then some ⟨u.log2, h.2⟩ else none := by
  unfold singleAt
  dsimp only
  by_cases lt : u.log2 < n
  · rw [dite_eq_left lt]
    have hb := T.bits_eq ⟨u.log2, lt⟩
    simp only [Fin.getElem_fin] at hb
    rw [hb]
    by_cases e : u = 2 ^ u.log2
    · rw [dite_eq_left ⟨e, lt⟩, ite_eq_left (beq_iff_eq.mpr e)]
    · rw [dite_eq_right (fun h => e h.1), ite_eq_right (fun h => e (beq_iff_eq.mp h))]
  · rw [dite_eq_right lt, dite_eq_right (fun h => lt h.2)]

/-! ### States -/

/-- A state of the search with the frozen coordinates as the bits of `fz`. -/
structure FSt (n m : Nat) where
  point : Vector Nat n
  residue : Vector Int m
  fz : Nat

/-- The state of the reference search that a state stands for. -/
def FSt.toState (x : FSt n m) : State n m := ⟨x.point, x.residue, Vector.ofFn fun j => x.fz.testBit j.val⟩

theorem FSt.frozen_at (x : FSt n m) (j : Fin n) : x.toState.frozen[j] = x.fz.testBit j.val := by
  simp [FSt.toState]

theorem frozen_freeze (fz : Nat) (j : Fin n) :
    (Vector.ofFn fun i : Fin n => (fz ||| 2 ^ j.val).testBit i.val) =
      (Vector.ofFn fun i : Fin n => fz.testBit i.val).set j true := by
  refine Vector.ext fun i hi => ?_
  simp only [Vector.getElem_ofFn, Vector.getElem_set, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases e : j.val = i
  · simp [e]
  · simp [e]


/-! ### Vector loops -/

/-- `shiftBy c a b` by updates of a copy of `a`, from coordinate `i` on. -/
def shiftLoop (c : Int) (b : Vector Int m) (i : Nat) (acc : Vector Int m) : Vector Int m :=
  if h : i < m then shiftLoop c b (i + 1) (acc.set i (acc[i] + c * b[i])) else acc
termination_by m - i

theorem shiftLoop_eq (c : Int) (a b : Vector Int m) (i : Nat) (acc : Vector Int m)
    (h : ∀ j (hj : j < m), acc[j] = if j < i then a[j] + c * b[j] else a[j]) :
    shiftLoop c b i acc = Vector.zipWith (fun x y => x + c * y) a b := by
  unfold shiftLoop
  split
  · next hi =>
    apply shiftLoop_eq c a b (i + 1)
    intro j hj
    rw [Vector.getElem_set]
    split
    · next e => subst e; rw [h i hi, ite_eq_right (Nat.lt_irrefl i), ite_eq_left (Nat.lt_succ_self i)]
    · next ne =>
      rw [h j hj]
      by_cases lt : j < i
      · rw [ite_eq_left lt, ite_eq_left (Nat.lt_succ_of_lt lt)]
      · have : ¬ j < i + 1 := by omega
        rw [ite_eq_right lt, ite_eq_right this]
  · next hi =>
    refine Vector.ext fun j hj => ?_
    rw [h j hj, ite_eq_left (by omega), Vector.getElem_zipWith]
termination_by m - i

/-- `shiftBy` updating a copy of the residue in place. -/
def shiftByFast (c : Int) (a b : Vector Int m) : Vector Int m := shiftLoop c b 0 a

@[csimp] theorem shiftBy_eq_shiftByFast : @shiftBy = @shiftByFast := by
  funext m c a b
  rw [shiftBy, shiftByFast, shiftLoop_eq c a b 0 a (fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)])]

/-- `shift a b` by updates of a copy of `a`, from coordinate `i` on. -/
def addLoop (b : Vector Int m) (i : Nat) (acc : Vector Int m) : Vector Int m :=
  if h : i < m then addLoop b (i + 1) (acc.set i (acc[i] + b[i])) else acc
termination_by m - i

theorem addLoop_eq (a b : Vector Int m) (i : Nat) (acc : Vector Int m)
    (h : ∀ j (hj : j < m), acc[j] = if j < i then a[j] + b[j] else a[j]) :
    addLoop b i acc = Vector.zipWith (· + ·) a b := by
  unfold addLoop
  split
  · next hi =>
    apply addLoop_eq a b (i + 1)
    intro j hj
    rw [Vector.getElem_set]
    split
    · next e => subst e; rw [h i hi, ite_eq_right (Nat.lt_irrefl i), ite_eq_left (Nat.lt_succ_self i)]
    · next ne =>
      rw [h j hj]
      by_cases lt : j < i
      · rw [ite_eq_left lt, ite_eq_left (Nat.lt_succ_of_lt lt)]
      · have : ¬ j < i + 1 := by omega
        rw [ite_eq_right lt, ite_eq_right this]
  · next hi =>
    refine Vector.ext fun j hj => ?_
    rw [h j hj, ite_eq_left (by omega), Vector.getElem_zipWith]
termination_by m - i

/-- `shift` updating a copy of the residue in place. -/
def shiftFast (a b : Vector Int m) : Vector Int m := addLoop b 0 a

@[csimp] theorem shift_eq_shiftFast : @shift = @shiftFast := by
  funext m a b
  rw [shift, shiftFast, addLoop_eq a b 0 a (fun j hj => by rw [ite_eq_right (Nat.not_lt_zero j)])]

/-- `le g p` from coordinate `i` on, stopping at the first coordinate where
`g` is above `p`. -/
def leFrom (g p : Vector Nat n) (i : Nat) : Bool :=
  if h : i < n then decide (g[i] ≤ p[i]) && leFrom g p (i + 1) else true
termination_by n - i

theorem leFrom_eq (g p : Vector Nat n) (i : Nat) :
    leFrom g p i = decide (∀ j (hj : j < n), i ≤ j → g[j] ≤ p[j]) := by
  unfold leFrom
  split
  · next hi =>
    rw [leFrom_eq g p (i + 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨here, later⟩ j hj le
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact later j hj lt
      · exact here
    · intro all
      exact ⟨all i hi (Nat.le_refl i), fun j hj le => all j hj (Nat.le_of_succ_le le)⟩
  · next hi =>
    symm
    apply decide_eq_true
    intro j hj le
    omega
termination_by n - i

/-- `minimal` stopping at the first coordinate that decides each comparison. -/
def minimalE (p : Vector Nat n) : List (Vector Nat n) → Bool
  | [] => true
  | g :: gs => !leFrom g p 0 && minimalE p gs

theorem minimalE_eq (p : Vector Nat n) : ∀ found : List (Vector Nat n), minimalE p found = minimal found p
  | [] => rfl
  | g :: gs => by
    have same : leFrom g p 0 = le g p := by
      rw [leFrom_eq, le]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h i => h i.val i.isLt (Nat.zero_le _), fun h j hj _ => h ⟨j, hj⟩⟩
    rw [minimalE, minimalE_eq p gs, same]
    simp [minimal]

/-- Whether a value is the bound. -/
def atBound : Option Nat → Nat → Bool
  | some u, v => u == v
  | none, _ => false

theorem atBound_eq (b : Option Nat) (v : Nat) : atBound b v = decide (b = some v) := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [atBound]


/-! ### One equation -/

/-- Whether some coordinate can move the residue `d` of an equation towards
zero, given the masks of the movable coordinates with a positive and with a
negative coefficient. -/
@[inline] def rowOk (d : Int) (uP uN : Nat) : Bool :=
  d == 0 || (decide (0 < d) && uN != 0) || (decide (d < 0) && uP != 0)

/-- Whether equation `r` stops the expansion of a state whose coordinates that
are not frozen are the bits of `live`: no coordinate can balance it, or a
single one can move it. -/
@[inline] def rowBad {cols : Vector (Vector Int m) n} (T : Tab cols) (live : Nat) (x : FSt n m) (r : Fin m) : Bool :=
  let uP := T.pos[r] &&& live
  let uN := T.neg[r] &&& live
  let u := uP ||| uN
  !rowOk x.residue[r] uP uN || (singleAt T u).isSome

theorem live_bit {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (j : Fin n) :
    (T.full ^^^ fz).testBit j.val = !fz.testBit j.val := by
  rw [Nat.testBit_xor, T.full_eq, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt, Bool.true_xor]

theorem pos_bit {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (i : Nat) :
    (T.pos[r] &&& (T.full ^^^ fz)).testBit i =
      if h : i < n then decide (0 < cols[(⟨i, h⟩ : Fin n)][r]) && !fz.testBit i else false := by
  rw [Nat.testBit_and, T.pos_eq, posMask, testBit_maskOf]
  split
  · next h => rw [live_bit T fz ⟨i, h⟩]
  · rfl

theorem neg_bit {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (i : Nat) :
    (T.neg[r] &&& (T.full ^^^ fz)).testBit i =
      if h : i < n then decide (cols[(⟨i, h⟩ : Fin n)][r] < 0) && !fz.testBit i else false := by
  rw [Nat.testBit_and, T.neg_eq, negMask, testBit_maskOf]
  split
  · next h => rw [live_bit T fz ⟨i, h⟩]
  · rfl

theorem mov_bit {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (i : Nat) :
    ((T.pos[r] &&& (T.full ^^^ fz)) ||| (T.neg[r] &&& (T.full ^^^ fz))).testBit i =
      if h : i < n then (!fz.testBit i && cols[(⟨i, h⟩ : Fin n)][r] != 0) else false := by
  rw [Nat.testBit_or, pos_bit, neg_bit]
  split
  · next h =>
    have c := cols[(⟨i, h⟩ : Fin n)][r]
    cases fz.testBit i <;> simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false,
      Bool.or_false, Bool.true_and, Bool.false_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  · rfl

theorem pos_bit_fin {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (j : Fin n) :
    (T.pos[r] &&& (T.full ^^^ fz)).testBit j.val = (decide (0 < cols[j][r]) && !fz.testBit j.val) := by
  rw [pos_bit, dite_eq_left j.isLt]

theorem neg_bit_fin {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (j : Fin n) :
    (T.neg[r] &&& (T.full ^^^ fz)).testBit j.val = (decide (cols[j][r] < 0) && !fz.testBit j.val) := by
  rw [neg_bit, dite_eq_left j.isLt]

theorem mov_bit_fin {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (j : Fin n) :
    ((T.pos[r] &&& (T.full ^^^ fz)) ||| (T.neg[r] &&& (T.full ^^^ fz))).testBit j.val =
      (!fz.testBit j.val && cols[j][r] != 0) := by
  rw [mov_bit, dite_eq_left j.isLt]

/-- The movable coordinates of an equation are the bits of a mask. -/
theorem movable_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (x : FSt n m) (r : Fin m) :
    movable cols x.toState r = (List.finRange n).filter fun j =>
      ((T.pos[r] &&& (T.full ^^^ x.fz)) ||| (T.neg[r] &&& (T.full ^^^ x.fz))).testBit j.val := by
  unfold movable
  congr 1
  funext j
  rw [mov_bit_fin, FSt.frozen_at]

theorem bits_below {cols : Vector (Vector Int m) n} (T : Tab cols) (fz : Nat) (r : Fin m) (i : Nat) (h : n ≤ i) :
    ((T.pos[r] &&& (T.full ^^^ fz)) ||| (T.neg[r] &&& (T.full ^^^ fz))).testBit i = false := by
  rw [mov_bit, dite_eq_right (by omega)]

/-- The indices below `n` of the bits of a number, when it has no bit above. -/
theorem filter_single (u : Nat) (above : ∀ i, n ≤ i → u.testBit i = false) :
    (u = 2 ^ u.log2 → ∃ h : u.log2 < n, ((List.finRange n).filter fun j => u.testBit j.val) = [⟨u.log2, h⟩]) ∧
    (∀ j : Fin n, ((List.finRange n).filter fun j => u.testBit j.val) = [j] → u = 2 ^ u.log2 ∧ u.log2 = j.val) := by
  constructor
  · intro pow
    generalize hk : u.log2 = k at pow ⊢
    subst pow
    have lt : k < n := by
      apply Classical.byContradiction
      intro ge
      have := above k (by omega)
      rw [Nat.testBit_two_pow] at this
      simp at this
    refine ⟨lt, ?_⟩
    have mem : ∀ y : Fin n, y ∈ (List.finRange n).filter (fun j => (2 ^ k).testBit j.val) ↔ y = ⟨k, lt⟩ := by
      intro y
      rw [List.mem_filter, Nat.testBit_two_pow]
      simp only [List.mem_finRange, true_and, decide_eq_true_eq, Fin.ext_iff]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have nd : ((List.finRange n).filter fun j => (2 ^ k).testBit j.val).Nodup :=
      (List.nodup_finRange n).sublist List.filter_sublist
    generalize ((List.finRange n).filter fun j => (2 ^ k).testBit j.val) = L at mem nd
    match L, mem, nd with
    | [], mem, _ => exact absurd ((mem _).mpr rfl) (List.not_mem_nil)
    | [a], mem, _ => rw [(mem a).mp List.mem_cons_self]
    | a :: b :: rest, mem, nd =>
      have ea := (mem a).mp List.mem_cons_self
      have eb := (mem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.nodup_cons] at nd
      exact absurd (List.mem_cons_self) (ea ▸ eb ▸ nd.1)
  · intro j one
    have bits : ∀ i, u.testBit i = (2 ^ j.val).testBit i := by
      intro i
      rw [Nat.testBit_two_pow]
      by_cases hi : i < n
      · have := congrArg (fun L => (⟨i, hi⟩ : Fin n) ∈ L) one
        simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_singleton] at this
        apply Bool.eq_iff_iff.mpr
        rw [this, decide_eq_true_iff, Fin.ext_iff]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · rw [above i (by omega)]
        symm
        apply decide_eq_false
        intro e
        have := j.isLt
        omega
    have eq := Nat.eq_of_testBit_eq bits
    rw [eq, Nat.log2_two_pow]
    exact ⟨rfl, rfl⟩

/-- `hopeful` by the masks. -/
theorem hopeful_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (x : FSt n m) (r : Fin m) :
    hopeful cols x.toState r = rowOk x.residue[r] (T.pos[r] &&& (T.full ^^^ x.fz)) (T.neg[r] &&& (T.full ^^^ x.fz)) := by
  unfold hopeful rowOk
  rw [movable_eq T x r]
  have d := x.toState.residue[r]
  show (x.residue[r] == 0 || _) = _
  rw [Bool.or_assoc]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_filter, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨j, bit, neg⟩
    rw [show x.toState.residue = x.residue from rfl] at neg
    rw [mov_bit_fin, Bool.and_eq_true, Bool.not_eq_true'] at bit
    by_cases dpos : 0 < x.residue[r]
    · left
      refine ⟨dpos, fun z => ?_⟩
      have hb := neg_bit_fin T x.fz r j
      rw [z, Nat.zero_testBit] at hb
      have cneg : cols[j][r] < 0 := by
        apply Classical.byContradiction
        intro nn
        have : 0 ≤ x.residue[r] * cols[j][r] := Int.mul_nonneg (by omega) (by omega)
        omega
      rw [bit.1, decide_eq_true cneg] at hb
      cases hb
    · right
      have dneg : x.residue[r] < 0 := by
        apply Classical.byContradiction
        intro nn
        have : x.residue[r] = 0 := by omega
        rw [this, Int.zero_mul] at neg
        omega
      refine ⟨dneg, fun z => ?_⟩
      have hb := pos_bit_fin T x.fz r j
      rw [z, Nat.zero_testBit] at hb
      have cpos : 0 < cols[j][r] := by
        apply Classical.byContradiction
        intro nn
        have : 0 ≤ x.residue[r] * cols[j][r] := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        omega
      rw [bit.1, decide_eq_true cpos] at hb
      cases hb
  · rintro (⟨dpos, nz⟩ | ⟨dneg, nz⟩)
    · obtain ⟨i, hi⟩ := (ne_zero_iff_testBit _).mp nz
      rw [neg_bit] at hi
      split at hi
      · next h =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hi
        refine ⟨⟨i, h⟩, ?_, Int.mul_neg_of_pos_of_neg dpos hi.1⟩
        rw [mov_bit, dite_eq_left h, hi.2, Bool.true_and, bne_iff_ne]
        exact Int.ne_of_lt hi.1
      · cases hi
    · obtain ⟨i, hi⟩ := (ne_zero_iff_testBit _).mp nz
      rw [pos_bit] at hi
      split at hi
      · next h =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hi
        refine ⟨⟨i, h⟩, ?_, Int.mul_neg_of_neg_of_pos dneg hi.1⟩
        rw [mov_bit, dite_eq_left h, hi.2, Bool.true_and, bne_iff_ne]
        exact (Int.ne_of_lt hi.1).symm
      · cases hi


/-! ### The equation checks -/

/-- The first equation in the list that stops the expansion. -/
def findRow {cols : Vector (Vector Int m) n} (T : Tab cols) (live : Nat) (x : FSt n m) : List (Fin m) → Option (Fin m)
  | [] => none
  | r :: rs => if rowBad T live x r then some r else findRow T live x rs

theorem rowBad_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (x : FSt n m) (r : Fin m) :
    rowBad T (T.full ^^^ x.fz) x r = (!hopeful cols x.toState r || (movable cols x.toState r).length == 1) := by
  unfold rowBad
  dsimp only
  rw [hopeful_eq T x r]
  congr 1
  have above := bits_below T x.fz r
  obtain ⟨single, back⟩ := @filter_single n ((T.pos[r] &&& (T.full ^^^ x.fz)) ||| (T.neg[r] &&& (T.full ^^^ x.fz))) above
  rw [movable_eq T x r, singleAt_eq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro some
    split at some
    · next h =>
      obtain ⟨_, eq⟩ := single h.1
      rw [eq]; rfl
    · cases some
  · intro one
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp one
    obtain ⟨pow, e⟩ := back j hj
    rw [dite_eq_left ⟨pow, e ▸ j.isLt⟩]
    rfl

theorem findRow_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (x : FSt n m) :
    ∀ l : List (Fin m), findRow T (T.full ^^^ x.fz) x l =
      l.find? fun r => !hopeful cols x.toState r || (movable cols x.toState r).length == 1
  | [] => rfl
  | r :: rs => by
    rw [findRow, List.find?_cons, rowBad_eq, findRow_eq T x rs]
    cases (!hopeful cols x.toState r || (movable cols x.toState r).length == 1) <;> rfl

/-- What the equation checks make of a state. -/
inductive VerdictF (n m : Nat) where
  | dead
  | forced (x : FSt n m)
  | open (x : FSt n m)

/-- The verdict of the reference that a verdict stands for. -/
def VerdictF.toVerdict : VerdictF n m → Verdict n m
  | .dead => .dead
  | .forced x => .forced x.toState
  | .open x => .open x.toState

/-- `check` on masks. -/
def checkF {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) : Nat → FSt n m → VerdictF n m
  | 0, x => .open x
  | k + 1, x =>
    let live := T.full ^^^ x.fz
    match findRow T live x T.eqs with
    | none => .open x
    | some r =>
      let d := x.residue[r]
      let uP := T.pos[r] &&& live
      let uN := T.neg[r] &&& live
      if !rowOk d uP uN then .dead else
      let u := uP ||| uN
      match singleAt T u with
      | some j =>
        let c := cols[j][r]
        if d = 0 then checkF T upper found k { x with fz := x.fz ||| T.bits[j] }
        else if d % c = 0 then
          let delta := -d / c
          let p := x.point.set j (x.point[j] + delta.toNat)
          if fits upper[j] p[j] && minimalE p found then
            .forced ⟨p, shiftBy (delta.toNat : Int) x.residue cols[j], x.fz ||| T.bits[j]⟩
          else .dead
        else .dead
      | none => .open x

theorem toState_freeze (x : FSt n m) (j : Nat) (h : j < n) :
    ({ x with fz := x.fz ||| 2 ^ j } : FSt n m).toState =
      { x.toState with frozen := x.toState.frozen.set j true h } := by
  simp only [FSt.toState]
  congr 1
  exact frozen_freeze x.fz ⟨j, h⟩

theorem toState_mk (p : Vector Nat n) (res : Vector Int m) (fz j : Nat) (h : j < n) :
    (⟨p, res, fz ||| 2 ^ j⟩ : FSt n m).toState =
      ⟨p, res, (Vector.ofFn fun i : Fin n => fz.testBit i.val).set j true h⟩ := by
  simp only [FSt.toState]
  congr 1
  exact frozen_freeze fz ⟨j, h⟩

@[simp] theorem FSt.toState_point (x : FSt n m) : x.toState.point = x.point := rfl
@[simp] theorem FSt.toState_residue (x : FSt n m) : x.toState.residue = x.residue := rfl

theorem checkF_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (k : Nat) (x : FSt n m) :
    (checkF T upper found k x).toVerdict = check cols upper found k x.toState := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [checkF, check]
    dsimp only
    rw [findRow_eq, T.eqs_eq, ← issue]
    cases issue cols x.toState with
    | none => rfl
    | some r =>
      dsimp only
      rw [← hopeful_eq T x r]
      cases hopeful cols x.toState r with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have above := bits_below T x.fz r
        obtain ⟨single, back⟩ := @filter_single n ((T.pos[r] &&& (T.full ^^^ x.fz)) ||| (T.neg[r] &&& (T.full ^^^ x.fz))) above
        have hs := singleAt_eq T ((T.pos[r] &&& (T.full ^^^ x.fz)) ||| (T.neg[r] &&& (T.full ^^^ x.fz)))
        cases e : singleAt T ((T.pos[r] &&& (T.full ^^^ x.fz)) ||| (T.neg[r] &&& (T.full ^^^ x.fz))) with
        | some j =>
          rw [e] at hs
          split at hs
          · next h =>
            obtain ⟨lt, eq⟩ := single h.1
            cases hs
            rw [movable_eq T x r, eq]
            dsimp only
            simp only [FSt.toState_point, FSt.toState_residue, minimalE_eq]
            have hb := T.bits_eq ⟨_, lt⟩
            rw [hb]
            by_cases d0 : x.residue[r] = 0
            · simp only [d0, ↓reduceIte]
              rw [ih, toState_freeze x _ lt]
              rfl
            · simp only [d0, ↓reduceIte]
              by_cases dv : x.residue[r] % cols[(⟨_, lt⟩ : Fin n)][r] = 0
              · simp only [dv, ↓reduceIte]
                split
                · next hc => simp only [hc, ↓reduceIte, VerdictF.toVerdict, toState_mk _ _ _ _ lt]; rfl
                · next hc => simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
              · simp only [dv, ↓reduceIte]
                rfl
          · cases hs
        | none =>
          rw [e] at hs
          split at hs
          · cases hs
          · next h =>
            rw [movable_eq T x r]
            generalize hL : (List.filter _ (List.finRange n)) = L
            match L, hL with
            | [], _ => rfl
            | [j], hL =>
              exfalso
              obtain ⟨pow, e⟩ := back j hL
              exact h ⟨pow, e ▸ j.isLt⟩
            | _ :: _ :: _, _ => rfl

/-! ### Children -/

/-- The children of a state, as `kids` gives them, put on the stack `acc` in
the order of `(kids …).reverse ++ acc`. `fz` holds the frozen coordinates
of the next child, as the bits of a number. -/
def kidsOnto {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (x : FSt n m) : List (Fin n) → Nat → List (FSt n m) → List (FSt n m)
  | [], _, acc => acc
  | i :: is, fz, acc =>
    if !fz.testBit i.val && decide (scalarE x.residue T.colz[i] 0 < 0) then
      let fz' := fz ||| T.bits[i]
      let p := bump x.point i
      if minimalE p found then
        kidsOnto T upper found x is fz'
          (⟨p, shift x.residue cols[i], if atBound upper[i] p[i] then fz' else fz⟩ :: acc)
      else kidsOnto T upper found x is fz' acc
    else kidsOnto T upper found x is fz acc

theorem kidsOnto_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (x : FSt n m) :
    ∀ (is : List (Fin n)) (fz : Nat) (acc : List (FSt n m)),
      (kidsOnto T upper found x is fz acc).map FSt.toState =
        (kids cols upper found x.toState is (Vector.ofFn fun j : Fin n => fz.testBit j.val)).reverse ++
          acc.map FSt.toState
  | [], _, _ => rfl
  | i :: is, fz, acc => by
    rw [kidsOnto, kids]
    have fzAt : (Vector.ofFn fun j : Fin n => fz.testBit j.val)[i] = fz.testBit i.val := by simp
    have cond : (!fz.testBit i.val && decide (scalarE x.residue T.colz[i] 0 < 0)) = true ↔
        ((Vector.ofFn fun j : Fin n => fz.testBit j.val)[i] = false ∧ scalar x.toState.residue cols[i] < 0) := by
      rw [fzAt, T.colz_eq, scalarE_eq, FSt.toState_residue]
      simp
    have freeze : (Vector.ofFn fun j : Fin n => fz.testBit j.val).set i true =
        Vector.ofFn fun j : Fin n => (fz ||| T.bits[i]).testBit j.val := by
      rw [T.bits_eq, frozen_freeze]
    by_cases c : (!fz.testBit i.val && decide (scalarE x.residue T.colz[i] 0 < 0)) = true
    · rw [ite_eq_left c, ite_eq_left (cond.mp c)]
      dsimp only
      rw [minimalE_eq, FSt.toState_point]
      split
      · rw [kidsOnto_eq T upper found x is, List.reverse_cons, List.append_assoc, freeze]
        simp only [List.map_cons, List.singleton_append]
        congr 2
        simp only [FSt.toState, atBound_eq]
        congr 1
        split
        · next h => rw [ite_eq_left (of_decide_eq_true h)]
        · next h => rw [ite_eq_right (fun e => h (decide_eq_true e))]
      · rw [kidsOnto_eq T upper found x is, freeze]
    · rw [ite_eq_right c, ite_eq_right (fun h => c (cond.mpr h))]
      exact kidsOnto_eq T upper found x is fz acc

/-! ### The search -/

/-- `search` on masks. -/
def searchF [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n) :
    Nat → List (FSt n m) → List (Vector Nat n) → Option (List (Vector Nat n))
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, x :: stack, found =>
    if decide (∀ r : Fin m, x.residue[r] = 0) then searchF T upper fuel stack (x.point :: found)
    else match checkF T upper found (n + 1) x with
      | .dead => searchF T upper fuel stack found
      | .forced y => searchF T upper fuel (y :: stack) found
      | .open y => searchF T upper fuel (kidsOnto T upper found y T.coords y.fz stack) found

/-- `searchF` as it is compiled: every step asks first, and a search told to
stop reports an exhausted budget. -/
private def searchFAsking [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols)
    (upper : Vector (Option Nat) n) :
    Nat → List (FSt n m) → List (Vector Nat n) → Option (List (Vector Nat n))
  | _, [], found => some found
  | 0, _ :: _, _ => none
  | fuel + 1, x :: stack, found =>
    if Interrupt.poll () then none else
    if decide (∀ r : Fin m, x.residue[r] = 0) then searchFAsking T upper fuel stack (x.point :: found)
    else match checkF T upper found (n + 1) x with
      | .dead => searchFAsking T upper fuel stack found
      | .forced y => searchFAsking T upper fuel (y :: stack) found
      | .open y => searchFAsking T upper fuel (kidsOnto T upper found y T.coords y.fz stack) found

@[csimp] private theorem searchF_eq_asking : @searchF = @searchFAsking := by
  funext n m i cols T upper fuel stack found
  induction fuel generalizing stack found with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons x stack =>
      simp only [searchF, searchFAsking, Interrupt.quiet, Bool.false_eq_true, ite_false]
      split <;> (try split) <;> simp only [ih]

theorem searchF_eq [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (fuel : Nat) (stack : List (FSt n m)) (found : List (Vector Nat n)) :
    searchF T upper fuel stack found = search cols upper fuel (stack.map FSt.toState) found := by
  induction fuel generalizing stack found with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons x stack =>
      rw [searchF, List.map_cons, search, ← checkF_eq T upper found (n + 1) x]
      split
      · next h1 =>
        split
        · exact ih _ _
        · next h2 => exact absurd h1 h2
      · next h1 =>
        have h1' : (decide (∀ r : Fin m, x.toState.residue[r] = 0) = true) = False := eq_false h1
        simp only [h1', ↓reduceIte]
        cases checkF T upper found (n + 1) x with
        | dead => exact ih _ _
        | forced y => exact ih (y :: stack) found
        | «open» y =>
          show searchF T upper fuel (kidsOnto T upper found y T.coords y.fz stack) found = _
          rw [ih, kidsOnto_eq, T.coords_eq]
          rfl


/-! ### The first states and the basis -/

/-- `first` with the frozen coordinates as masks: the earlier coordinates, and
the coordinate itself when its bound is one. -/
def firstF {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n) : List (FSt n m) :=
  (List.finRange n).reverse.map fun (i : Fin n) =>
    ⟨(Vector.replicate n 0).set i.val 1 i.isLt, cols[i],
      (T.bits[i] - 1) ||| (if upper[i] == some 1 then T.bits[i] else 0)⟩

theorem firstF_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n) :
    (firstF T upper).map FSt.toState = first cols upper := by
  rw [first_eq_firstFast, firstF, firstFast, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, FSt.toState, T.bits_eq]
  congr 1
  rw [frozenAt_eq]
  refine Vector.ext fun j hj => ?_
  simp only [Vector.getElem_ofFn, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  congr 1
  split
  · next h =>
    rw [Nat.testBit_two_pow]
    simp only [h, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Fin.ext_iff]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  · next h =>
    rw [Nat.zero_testBit]
    simp only [beq_iff_eq] at h
    simp only [Fin.getElem_fin] at h
    simp [h]

/-- `basis` by `searchF`. -/
def basisF [Interrupt] (cols : Vector (Vector Int m) n) (upper : Vector (Option Nat) n) (fuel : Nat) :
    Option (List (Vector Nat n)) :=
  let T := Tab.of cols
  (searchF T upper fuel (firstF T upper) []).map List.reverse

theorem basisF_eq : @basisF = @basis := by
  funext n m i cols upper fuel
  rw [basisF, basis, searchF_eq, firstF_eq]

end Tamarin.MaudeUnify.Dioph
