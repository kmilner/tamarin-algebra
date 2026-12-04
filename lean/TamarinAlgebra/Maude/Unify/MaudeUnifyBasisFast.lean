import TamarinAlgebra.Maude.Unify.MaudeUnifyDiophantine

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
namespace TamarinAlgebra.MaudeUnify.Dioph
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

/-! ### Building the tables -/

/-- `2 ^ k` by additions. -/
def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => let p := pow2 k; p + p

theorem pow2_eq : ∀ k, pow2 k = 2 ^ k
  | 0 => rfl
  | k + 1 => by show pow2 k + pow2 k = _; rw [pow2_eq k, Nat.pow_succ]; omega

/-- `colEntries` by a loop that reads the column once. -/
def colEntriesFast (cols : Vector (Vector Int m) n) (i : Fin n) : List (Fin m × Int) :=
  let col := cols[i]
  Fin.foldr m (fun r acc => let c := col[r]; if c = 0 then acc else (r, c) :: acc) []

theorem colEntriesFast_eq (cols : Vector (Vector Int m) n) (i : Fin n) :
    colEntriesFast cols i = colEntries cols i := by
  unfold colEntriesFast colEntries
  rw [Fin.foldr_eq_finRange_foldr]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldr_cons, ih, List.filterMap_cons]
    by_cases z : cols[i][r] = 0
    · simp only [z, ↓reduceIte]
    · simp only [z, ↓reduceIte]

/-- Set bit `b` in the positive or the negative mask of the equation of each
entry of a column, by the sign of the entry. -/
def addEntries (b : Nat) : List (Fin m × Int) → Vector Nat m → Vector Nat m → Vector Nat m × Vector Nat m
  | [], P, N => (P, N)
  | (r, c) :: rest, P, N =>
    if 0 < c then addEntries b rest (P.set r (P[r] ||| b)) N
    else addEntries b rest P (N.set r (N[r] ||| b))

theorem set_or_testBit (P : Vector Nat m) (r' r : Fin m) (b i : Nat) :
    (P.set r' (P[r'] ||| b))[r].testBit i = (P[r].testBit i || (decide (r' = r) && b.testBit i)) := by
  by_cases e : r' = r
  · subst e; simp [Nat.testBit_or]
  · have : r'.val ≠ r.val := fun h => e (Fin.ext h)
    simp [this, e]

theorem fin_beq (a b : Fin m) : (a == b) = decide (a = b) := by
  by_cases e : a = b <;> simp [e]

theorem addEntries_bits (b : Nat) (r : Fin m) (i : Nat) :
    ∀ (l : List (Fin m × Int)) (P N : Vector Nat m),
      (addEntries b l P N).1[r].testBit i =
          (P[r].testBit i || (b.testBit i && l.any fun e => e.1 == r && decide (0 < e.2))) ∧
        (addEntries b l P N).2[r].testBit i =
          (N[r].testBit i || (b.testBit i && l.any fun e => e.1 == r && decide (¬ 0 < e.2)))
  | [], P, N => by simp [addEntries]
  | (r', c) :: rest, P, N => by
    rw [addEntries]
    split
    · next pos =>
      obtain ⟨h1, h2⟩ := addEntries_bits b r i rest (P.set r' (P[r'] ||| b)) N
      rw [h1, h2, set_or_testBit, List.any_cons, List.any_cons, fin_beq]
      simp only [decide_eq_true pos, decide_not, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
      refine ⟨?_, by first | rfl | trivial⟩
      generalize P[r].testBit i = x
      generalize b.testBit i = y
      generalize decide (r' = r) = z
      generalize (rest.any fun e => e.1 == r && decide (0 < e.2)) = w
      cases x <;> cases y <;> cases z <;> cases w <;> rfl
    · next npos =>
      obtain ⟨h1, h2⟩ := addEntries_bits b r i rest P (N.set r' (N[r'] ||| b))
      rw [h1, h2, set_or_testBit, List.any_cons, List.any_cons, fin_beq]
      simp only [decide_eq_false npos, decide_not, Bool.not_false, Bool.and_false, Bool.false_or, Bool.and_true]
      refine ⟨by first | rfl | trivial, ?_⟩
      generalize N[r].testBit i = x
      generalize b.testBit i = y
      generalize decide (r' = r) = z
      generalize (rest.any fun e => e.1 == r && !decide (0 < e.2)) = w
      cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem mem_colEntries (cols : Vector (Vector Int m) n) (j : Fin n) (r : Fin m) (c : Int) :
    (r, c) ∈ colEntries cols j ↔ c = cols[j][r] ∧ c ≠ 0 := by
  rw [colEntries, List.mem_filterMap]
  constructor
  · rintro ⟨r', -, h⟩
    split at h
    · cases h
    · next ne =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, ne⟩
  · rintro ⟨rfl, ne⟩
    exact ⟨r, List.mem_finRange r, by rw [ite_eq_right ne]⟩

theorem any_colEntries (cols : Vector (Vector Int m) n) (j : Fin n) (r : Fin m) (p : Int → Bool) (p0 : p 0 = false) :
    ((colEntries cols j).any fun e => e.1 == r && p e.2) = p cols[j][r] := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨r', c⟩, mem, h⟩
    rw [Bool.and_eq_true, fin_beq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [(mem_colEntries cols j r' c).mp mem |>.1] at h
    exact h
  · intro h
    have ne : cols[j][r] ≠ 0 := fun z => by rw [z, p0] at h; cases h
    refine ⟨(r, cols[j][r]), (mem_colEntries cols j r _).mpr ⟨rfl, ne⟩, ?_⟩
    simp only [Bool.and_eq_true, fin_beq, decide_true, true_and]
    exact h

/-- The masks of all equations, from the entries of the columns in the list. -/
def tabMasks (bits : Vector Nat n) (colz : Vector (List (Fin m × Int)) n) :
    List (Fin n) → Vector Nat m → Vector Nat m → Vector Nat m × Vector Nat m
  | [], P, N => (P, N)
  | j :: js, P, N =>
    let pn := addEntries bits[j] colz[j] P N
    tabMasks bits colz js pn.1 pn.2

theorem tabMasks_bits (cols : Vector (Vector Int m) n) (bits : Vector Nat n)
    (colz : Vector (List (Fin m × Int)) n) (hc : ∀ j : Fin n, colz[j] = colEntries cols j) (r : Fin m) (i : Nat) :
    ∀ (l : List (Fin n)) (P N : Vector Nat m),
      (tabMasks bits colz l P N).1[r].testBit i =
          (P[r].testBit i || l.any fun j => bits[j].testBit i && decide (0 < cols[j][r])) ∧
        (tabMasks bits colz l P N).2[r].testBit i =
          (N[r].testBit i || l.any fun j => bits[j].testBit i && decide (cols[j][r] < 0))
  | [], P, N => by simp [tabMasks]
  | j :: js, P, N => by
    have anyP := any_colEntries cols j r (fun c => decide (0 < c)) rfl
    have anyN := any_colEntries cols j r (fun c => decide (¬ 0 < c) && c != 0) rfl
    have sign : (decide (¬ 0 < cols[j][r]) && cols[j][r] != 0) = decide (cols[j][r] < 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      omega
    have anyN' : (colz[j].any fun e => e.1 == r && decide (¬ 0 < e.2)) = decide (cols[j][r] < 0) := by
      rw [hc, ← sign, ← anyN]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨⟨r', c⟩, he, h⟩ <;> refine ⟨(r', c), he, ?_⟩ <;>
        have nz := ((mem_colEntries cols j r' c).mp he).2 <;> simp_all
    obtain ⟨e1, e2⟩ := addEntries_bits bits[j] r i colz[j] P N
    obtain ⟨t1, t2⟩ := tabMasks_bits cols bits colz hc r i js (addEntries bits[j] colz[j] P N).1
      (addEntries bits[j] colz[j] P N).2
    rw [tabMasks, t1, t2, e1, e2, hc j, anyP, ← hc j, anyN', List.any_cons, List.any_cons]
    constructor <;> simp only [Bool.or_assoc]

theorem tabMasks_eq (cols : Vector (Vector Int m) n) (bits : Vector Nat n) (hb : ∀ j : Fin n, bits[j] = 2 ^ j.val)
    (colz : Vector (List (Fin m × Int)) n) (hc : ∀ j : Fin n, colz[j] = colEntries cols j) (r : Fin m) :
    (tabMasks bits colz (List.finRange n) (Vector.replicate m 0) (Vector.replicate m 0)).1[r] = posMask cols r ∧
      (tabMasks bits colz (List.finRange n) (Vector.replicate m 0) (Vector.replicate m 0)).2[r] = negMask cols r := by
  have key : ∀ (f : Fin n → Bool) (i : Nat),
      ((List.finRange n).any fun j => bits[j].testBit i && f j) = (if h : i < n then f ⟨i, h⟩ else false) := by
    intro f i
    split
    · next h =>
      apply Bool.eq_iff_iff.mpr
      simp only [hb, Nat.testBit_two_pow, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨j, e, p⟩ => by subst e; exact p, fun p => ⟨⟨i, h⟩, rfl, p⟩⟩
    · next h =>
      apply Bool.eq_false_iff.mpr
      simp only [hb, Nat.testBit_two_pow, ne_eq, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
      intro j e
      exact absurd (e ▸ j.isLt) h
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    have z : (Vector.replicate m (0 : Nat))[r].testBit i = false := by simp
    rw [(tabMasks_bits cols bits colz hc r i _ _ _).1, posMask, testBit_maskOf, z,
      Bool.false_or, key (fun j => decide (0 < cols[j][r]))]
  · apply Nat.eq_of_testBit_eq
    intro i
    have z : (Vector.replicate m (0 : Nat))[r].testBit i = false := by simp
    rw [(tabMasks_bits cols bits colz hc r i _ _ _).2, negMask, testBit_maskOf, z,
      Bool.false_or, key (fun j => decide (cols[j][r] < 0))]

theorem bits_spec (n : Nat) (j : Fin n) : (Vector.ofFn fun j : Fin n => pow2 j.val)[j] = 2 ^ j.val := by
  simp [pow2_eq]

theorem colz_spec (cols : Vector (Vector Int m) n) (i : Fin n) :
    (Vector.ofFn (colEntriesFast cols))[i] = colEntries cols i := by
  simp [colEntriesFast_eq]

/-- The tables of a system. -/
def Tab.of (cols : Vector (Vector Int m) n) : Tab cols :=
  let bits : Vector Nat n := Vector.ofFn fun j => pow2 j.val
  let colz : Vector (List (Fin m × Int)) n := Vector.ofFn (colEntriesFast cols)
  let pn := tabMasks bits colz (List.finRange n) (Vector.replicate m 0) (Vector.replicate m 0)
  ⟨bits, bits_spec n, pn.1, fun r => (tabMasks_eq cols bits (bits_spec n) colz (colz_spec cols) r).1,
    pn.2, fun r => (tabMasks_eq cols bits (bits_spec n) colz (colz_spec cols) r).2,
    colz, colz_spec cols, 2 ^ n - 1, rfl, List.finRange n, rfl, List.finRange m, rfl⟩

theorem pow_and_pred (k : Nat) : 2 ^ k &&& (2 ^ k - 1) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
  by_cases e : k = i
  · subst e; simp
  · simp [e]

/-- The coordinate whose bit is the only one of a mask, if it is one of the
`n` coordinates. A mask that is zero or has a bit below its lowest is
rejected before its logarithm is taken. -/
@[inline] def singleAt {cols : Vector (Vector Int m) n} (T : Tab cols) (u : Nat) : Option (Fin n) :=
  if u == 0 || (u &&& (u - 1)) != 0 then none else
  let k := u.log2
  if h : k < n then (if u == T.bits[k] then some ⟨k, h⟩ else none) else none

theorem singleAt_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (u : Nat) :
    singleAt T u = if h : u = 2 ^ u.log2 ∧ u.log2 < n then some ⟨u.log2, h.2⟩ else none := by
  unfold singleAt
  dsimp only
  split
  · next g =>
    rw [dite_eq_right]
    rintro ⟨e, -⟩
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at g
    rw [e] at g
    rcases g with g | g
    · exact absurd g (Nat.ne_of_gt (Nat.two_pow_pos _))
    · exact g (pow_and_pred _)
  · by_cases lt : u.log2 < n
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

/-- Add the entries of a column to a residue, updating a copy in place. -/
def addCol (v : Vector Int m) : List (Fin m × Int) → Vector Int m
  | [] => v
  | (r, c) :: rest => addCol (v.set r (v[r] + c)) rest

theorem addCol_filterMap (cols : Vector (Vector Int m) n) (i : Fin n) :
    ∀ (l : List (Fin m)) (v : Vector Int m), l.Nodup → ∀ r : Fin m,
      (addCol v (l.filterMap fun r => if cols[i][r] = 0 then none else some (r, cols[i][r])))[r] =
        v[r] + (if r ∈ l then cols[i][r] else 0)
  | [], v, _, r => by simp [addCol]
  | r0 :: l, v, nd, r => by
    rw [List.nodup_cons] at nd
    rw [List.filterMap_cons]
    by_cases z : cols[i][r0] = 0
    · rw [ite_eq_left z]
      dsimp only
      rw [addCol_filterMap cols i l v nd.2 r]
      by_cases e : r = r0
      · subst e
        have z' : cols[i.val][r.val] = 0 := z
        simp [z', nd.1]
      · simp [e]
    · rw [ite_eq_right z]
      dsimp only
      rw [addCol, addCol_filterMap cols i l _ nd.2 r]
      by_cases e : r = r0
      · subst e; simp [nd.1]
      · have : r0.val ≠ r.val := fun h => e (Fin.ext h).symm
        simp [e, this]

theorem addCol_eq (cols : Vector (Vector Int m) n) (i : Fin n) (v : Vector Int m) :
    addCol v (colEntries cols i) = shift v cols[i] := by
  refine Vector.ext fun r hr => ?_
  have := addCol_filterMap cols i (List.finRange m) v (List.nodup_finRange m) ⟨r, hr⟩
  simp only [List.mem_finRange, ite_true] at this
  rw [colEntries]
  exact this.trans (by rw [shift, Vector.getElem_zipWith]; rfl)

/-- The coordinates of a vector that are not zero, with their values, in order. -/
def sparseOf (g : Vector Nat n) : List (Fin n × Nat) :=
  Fin.foldr n (fun i acc => if g[i] = 0 then acc else (i, g[i]) :: acc) []

/-- Whether the listed values are at most the coordinates of `p`. -/
def leS (p : Vector Nat n) : List (Fin n × Nat) → Bool
  | [] => true
  | (i, v) :: rest => decide (v ≤ p[i]) && leS p rest

theorem leS_sparseOf (g p : Vector Nat n) : leS p (sparseOf g) = le g p := by
  have gen : ∀ l : List (Fin n), leS p (l.foldr (fun i acc => if g[i] = 0 then acc else (i, g[i]) :: acc) []) =
      l.all fun i => decide (g[i] ≤ p[i]) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, List.all_cons]
      by_cases z : g[i] = 0
      · rw [ite_eq_left z, ih, z]; simp
      · rw [ite_eq_right z, leS, ih]
  rw [sparseOf, Fin.foldr_eq_finRange_foldr, gen, le]
  apply Bool.eq_iff_iff.mpr
  simp

/-- `minimal` over the solutions found, each listed by `sparseOf`. -/
def minimalS (p : Vector Nat n) : List (List (Fin n × Nat)) → Bool
  | [] => true
  | g :: gs => !leS p g && minimalS p gs

theorem minimalS_eq (p : Vector Nat n) : ∀ found : List (Vector Nat n),
    minimalS p (found.map sparseOf) = minimal found p
  | [] => rfl
  | g :: gs => by
    rw [List.map_cons, minimalS, minimalS_eq p gs, leS_sparseOf]
    simp [minimal]

/-- Whether every coordinate from `i` on is zero. -/
def allZero (v : Vector Int m) (i : Nat) : Bool :=
  if h : i < m then v[i] == 0 && allZero v (i + 1) else true
termination_by m - i

theorem allZero_eq (v : Vector Int m) (i : Nat) :
    allZero v i = decide (∀ j (hj : j < m), i ≤ j → v[j] = 0) := by
  unfold allZero
  split
  · next hi =>
    rw [allZero_eq v (i + 1)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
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
termination_by m - i

theorem allZero_zero (v : Vector Int m) : allZero v 0 = decide (∀ r : Fin m, v[r] = 0) := by
  rw [allZero_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h r => h r.val r.isLt (Nat.zero_le _), fun h j hj _ => h ⟨j, hj⟩⟩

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
    (fs : List (List (Fin n × Nat))) : Nat → FSt n m → VerdictF n m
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
        if d = 0 then checkF T upper fs k { x with fz := x.fz ||| T.bits[j] }
        else if d % c = 0 then
          let delta := -d / c
          let p := x.point.set j (x.point[j] + delta.toNat)
          if fits upper[j] p[j] && minimalS p fs then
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
    (checkF T upper (found.map sparseOf) k x).toVerdict = check cols upper found k x.toState := by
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
            simp only [FSt.toState_point, FSt.toState_residue, minimalS_eq]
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

/-- `Nat.testBit` written out, so that the compiler inlines it. -/
@[inline] def bitAt (m i : Nat) : Bool := 1 &&& (m >>> i) != 0

theorem bitAt_eq (m i : Nat) : bitAt m i = m.testBit i := rfl

/-- The children of a state, as `kids` gives them, put on the stack `acc` in
the order of `(kids …).reverse ++ acc`. `fz` holds the frozen coordinates
of the next child, as the bits of a number. -/
def kidsOnto {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (fs : List (List (Fin n × Nat))) (x : FSt n m) : List (Fin n) → Nat → List (FSt n m) → List (FSt n m)
  | [], _, acc => acc
  | i :: is, fz, acc =>
    if !bitAt fz i.val && decide (scalarE x.residue T.colz[i] 0 < 0) then
      let fz' := fz ||| T.bits[i]
      let p := bump x.point i
      if minimalS p fs then
        kidsOnto T upper fs x is fz'
          (⟨p, addCol x.residue T.colz[i], if atBound upper[i] p[i] then fz' else fz⟩ :: acc)
      else kidsOnto T upper fs x is fz' acc
    else kidsOnto T upper fs x is fz acc

theorem kidsOnto_eq {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (found : List (Vector Nat n)) (x : FSt n m) :
    ∀ (is : List (Fin n)) (fz : Nat) (acc : List (FSt n m)),
      (kidsOnto T upper (found.map sparseOf) x is fz acc).map FSt.toState =
        (kids cols upper found x.toState is (Vector.ofFn fun j : Fin n => fz.testBit j.val)).reverse ++
          acc.map FSt.toState
  | [], _, _ => rfl
  | i :: is, fz, acc => by
    rw [kidsOnto, kids, bitAt_eq]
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
      rw [minimalS_eq, FSt.toState_point]
      split
      · rw [kidsOnto_eq T upper found x is, List.reverse_cons, List.append_assoc, freeze]
        simp only [List.map_cons, List.singleton_append]
        congr 2
        simp only [FSt.toState, atBound_eq, T.colz_eq, addCol_eq]
        congr 1
        split
        · next h => rw [ite_eq_left (of_decide_eq_true h)]
        · next h => rw [ite_eq_right (fun e => h (decide_eq_true e))]
      · rw [kidsOnto_eq T upper found x is, freeze]
    · rw [ite_eq_right c, ite_eq_right (fun h => c (cond.mpr h))]
      exact kidsOnto_eq T upper found x is fz acc

/-! ### The search -/

/-- `search` on masks. `fs` lists the solutions found by `sparseOf`. -/
def searchF [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n) :
    Nat → List (FSt n m) → List (Vector Nat n) → List (List (Fin n × Nat)) → Option (List (Vector Nat n))
  | _, [], found, _ => some found
  | 0, _ :: _, _, _ => none
  | fuel + 1, x :: stack, found, fs =>
    if allZero x.residue 0 then searchF T upper fuel stack (x.point :: found) (sparseOf x.point :: fs)
    else match checkF T upper fs (n + 1) x with
      | .dead => searchF T upper fuel stack found fs
      | .forced y => searchF T upper fuel (y :: stack) found fs
      | .open y => searchF T upper fuel (kidsOnto T upper fs y T.coords y.fz stack) found fs

/-- `searchF` as it is compiled: every step asks first, and a search told to
stop reports an exhausted budget. -/
private def searchFAsking [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols)
    (upper : Vector (Option Nat) n) :
    Nat → List (FSt n m) → List (Vector Nat n) → List (List (Fin n × Nat)) → Option (List (Vector Nat n))
  | _, [], found, _ => some found
  | 0, _ :: _, _, _ => none
  | fuel + 1, x :: stack, found, fs =>
    if Interrupt.poll () then none else
    if allZero x.residue 0 then searchFAsking T upper fuel stack (x.point :: found) (sparseOf x.point :: fs)
    else match checkF T upper fs (n + 1) x with
      | .dead => searchFAsking T upper fuel stack found fs
      | .forced y => searchFAsking T upper fuel (y :: stack) found fs
      | .open y => searchFAsking T upper fuel (kidsOnto T upper fs y T.coords y.fz stack) found fs

@[csimp] private theorem searchF_eq_asking : @searchF = @searchFAsking := by
  funext n m i cols T upper fuel stack found fs
  induction fuel generalizing stack found fs with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons x stack =>
      simp only [searchF, searchFAsking, Interrupt.quiet, Bool.false_eq_true, ite_false]
      split <;> (try split) <;> simp only [ih]

theorem searchF_eq [Interrupt] {cols : Vector (Vector Int m) n} (T : Tab cols) (upper : Vector (Option Nat) n)
    (fuel : Nat) (stack : List (FSt n m)) (found : List (Vector Nat n)) :
    searchF T upper fuel stack found (found.map sparseOf) =
      search cols upper fuel (stack.map FSt.toState) found := by
  induction fuel generalizing stack found with
  | zero => cases stack <;> rfl
  | succ fuel ih =>
    cases stack with
    | nil => rfl
    | cons x stack =>
      rw [searchF, List.map_cons, search, ← checkF_eq T upper found (n + 1) x, allZero_zero]
      split
      · next h1 =>
        split
        · rw [← List.map_cons]; exact ih _ _
        · next h2 => exact absurd h1 h2
      · next h1 =>
        have h1' : (decide (∀ r : Fin m, x.toState.residue[r] = 0) = true) = False := eq_false h1
        simp only [h1', ↓reduceIte]
        cases checkF T upper (found.map sparseOf) (n + 1) x with
        | dead => exact ih _ _
        | forced y => exact ih (y :: stack) found
        | «open» y =>
          show searchF T upper fuel (kidsOnto T upper (found.map sparseOf) y T.coords y.fz stack) found
            (found.map sparseOf) = _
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
  (searchF T upper fuel (firstF T upper) [] []).map List.reverse

theorem basisF_eq : @basisF = @basis := by
  funext n m i cols upper fuel
  rw [basisF, basis, ← firstF_eq (Tab.of cols), ← searchF_eq (Tab.of cols) upper fuel _ []]
  rfl

end TamarinAlgebra.MaudeUnify.Dioph
