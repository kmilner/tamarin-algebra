import TamarinAlgebra.Maude.Variants.MaudeVariantsMatch

/-!
# The matcher of Maude's `get variants`, without building the signature

The terms of the generator are dags over the signature `Sig y`, a structure of
functions of the symbol table `y`. A function on terms of the generator that
calls a function of `TamarinAlgebra.MaudeUnify` generic in the signature (`Dag.beq`,
`Dag.size`, `Dag.allVars`) passes it `Sig y`, and the compiled code builds that
structure, five closures and a constructor, at every such call. The copies
here of the matcher (`TamarinAlgebra.Maude.Variants.MaudeVariantsMatch`) and of the subsumption test
of the folder and of the unifier filter call copies of those functions written
for `D y` instead (`beqD`, `sizeD`, `allVarsD`), which need no signature. Each
copy is proved equal to its original.
-/
namespace TamarinAlgebra.MaudeVariants
open TamarinAlgebra MaudeUnify

variable {y : Syms}

/-! ### Dag functions without the signature -/

mutual
/-- `Dag.beq` on the dags of the generator. -/
def beqD : D y → D y → Bool
  | .var i, .var j => i == j
  | .atom a, .atom b => decide (a = b)
  | .free f xs, .free g ys => decide (f = g) && beqDL xs ys
  | .comm f a b, .comm g c d => decide (f = g) && beqD a c && beqD b d
  | .ac f xs, .ac g ys => decide (f = g) && beqDL xs ys
  | _, _ => false

/-- `Dag.beqList` on the dags of the generator. -/
def beqDL : List (D y) → List (D y) → Bool
  | [], [] => true
  | x :: xs, z :: zs => beqD x z && beqDL xs zs
  | _, _ => false
end

mutual
theorem beqD_eq : ∀ (a b : D y), beqD a b = Dag.beq a b
  | .var _, .var _ => rfl
  | .atom _, .atom _ => rfl
  | .free _ xs, .free _ ys => by simp only [beqD, Dag.beq, beqDL_eq xs ys]
  | .comm _ a b, .comm _ c d => by simp only [beqD, Dag.beq, beqD_eq a c, beqD_eq b d]
  | .ac _ xs, .ac _ ys => by simp only [beqD, Dag.beq, beqDL_eq xs ys]
  | .var _, .atom _ | .var _, .free _ _ | .var _, .comm _ _ _ | .var _, .ac _ _
  | .atom _, .var _ | .atom _, .free _ _ | .atom _, .comm _ _ _ | .atom _, .ac _ _
  | .free _ _, .var _ | .free _ _, .atom _ | .free _ _, .comm _ _ _ | .free _ _, .ac _ _
  | .comm _ _ _, .var _ | .comm _ _ _, .atom _ | .comm _ _ _, .free _ _ | .comm _ _ _, .ac _ _
  | .ac _ _, .var _ | .ac _ _, .atom _ | .ac _ _, .free _ _ | .ac _ _, .comm _ _ _ => rfl

theorem beqDL_eq : ∀ (xs ys : List (D y)), beqDL xs ys = Dag.beqList xs ys
  | [], [] => rfl
  | x :: xs, z :: zs => by simp only [beqDL, Dag.beqList, beqD_eq x z, beqDL_eq xs zs]
  | [], _ :: _ | _ :: _, [] => rfl
end

mutual
/-- `Dag.size` on the dags of the generator. -/
def sizeD : D y → Nat
  | .var _ | .atom _ => 1
  | .free _ args => 1 + sizeDL args
  | .comm _ l r => 1 + sizeD l + sizeD r
  | .ac _ args => 1 + sizeDL args

def sizeDL : List (D y) → Nat
  | [] => 0
  | d :: ds => sizeD d + sizeDL ds
end

mutual
theorem sizeD_eq : ∀ (d : D y), sizeD d = Dag.size d
  | .var _ | .atom _ => rfl
  | .free _ args => by simp only [sizeD, Dag.size, sizeDL_eq args]
  | .comm _ l r => by simp only [sizeD, Dag.size, sizeD_eq l, sizeD_eq r]
  | .ac _ args => by simp only [sizeD, Dag.size, sizeDL_eq args]

theorem sizeDL_eq : ∀ (ds : List (D y)), sizeDL ds = Dag.sizeList ds
  | [] => rfl
  | d :: ds => by simp only [sizeDL, Dag.sizeList, sizeD_eq d, sizeDL_eq ds]
end

/-- `Dag.allVars` on the dags of the generator. -/
def allVarsD (p : Nat → Bool) : D y → Bool
  | .var i => p i
  | .atom _ => true
  | .free _ args => args.attach.all fun ⟨d, _⟩ => allVarsD p d
  | .comm _ a b => allVarsD p a && allVarsD p b
  | .ac _ args => args.attach.all fun ⟨d, _⟩ => allVarsD p d

theorem allVarsD_eq (p : Nat → Bool) : ∀ (d : D y), allVarsD p d = Dag.allVars p d
  | .var _ => by simp only [allVarsD, Dag.allVars]
  | .atom _ => by simp only [allVarsD, Dag.allVars]
  | .free _ args => by
    simp only [allVarsD, Dag.allVars]
    congr 1; funext ⟨d, _⟩; exact allVarsD_eq p d
  | .comm _ a b => by simp only [allVarsD, Dag.allVars, allVarsD_eq p a, allVarsD_eq p b]
  | .ac _ args => by
    simp only [allVarsD, Dag.allVars]
    congr 1; funext ⟨d, _⟩; exact allVarsD_eq p d

/-- `removeOne` with `beqD`. -/
def removeOneF (x : D y) : List (D y) → Option (List (D y))
  | [] => none
  | z :: zs => if beqD x z then some zs else (removeOneF x zs).map (z :: ·)

theorem removeOneF_eq (x : D y) : ∀ (zs : List (D y)), removeOneF x zs = removeOne x zs
  | [] => rfl
  | z :: zs => by simp only [removeOneF, removeOne, beqD_eq, removeOneF_eq x zs] <;> rfl

/-- `removeAll` with `removeOneF`. -/
def removeAllF (xs ys : List (D y)) : Option (List (D y)) :=
  xs.foldlM (fun acc x => removeOneF x acc) ys

theorem removeAllF_eq (xs ys : List (D y)) : removeAllF xs ys = removeAll xs ys := by
  simp only [removeAllF, removeAll, removeOneF_eq] <;> rfl

/-- `runsOf` with `beqD`. -/
def runsOfF : List (D y) → List (D y × Nat)
  | [] => []
  | d :: ds => match runsOfF ds with
    | (e, m) :: rest => if beqD d e then (e, m + 1) :: rest else (d, 1) :: (e, m) :: rest
    | [] => [(d, 1)]

theorem runsOfF_eq : ∀ (ds : List (D y)), runsOfF ds = runsOf ds
  | [] => rfl
  | d :: ds => by simp only [runsOfF, runsOf, beqD_eq, runsOfF_eq ds]; rfl

/-- The first argument that is not a variable, and the others in order. -/
def splitNonVar : List (D y) → Option (D y × List (D y))
  | [] => none
  | d :: ds => if isVar d then (splitNonVar ds).map fun (q, r) => (q, d :: r) else some (d, ds)

theorem splitNonVar_eq : ∀ (ps : List (D y)), splitNonVar ps =
    match ps.findIdx? (fun d => !isVar d) with
    | some i => some (ps[i]?.getD (.var 0), ps.eraseIdx i)
    | none => none
  | [] => rfl
  | d :: ds => by
    rw [splitNonVar, List.findIdx?_cons, splitNonVar_eq ds]
    cases hd : isVar d
    · simp
    · cases ds.findIdx? (fun d => !isVar d) <;> simp

/-- `removeAllF (List.replicate m l).flatten`: remove the elements of `l`, `m` times. -/
def removeRepF : Nat → List (D y) → List (D y) → Option (List (D y))
  | 0, _, ss => some ss
  | m + 1, l, ss => match removeAllF l ss with
    | some ss => removeRepF m l ss
    | none => none

theorem removeAllF_append (xs zs ss : List (D y)) :
    removeAllF (xs ++ zs) ss = (removeAllF xs ss).bind (removeAllF zs) := by
  simp only [removeAllF, List.foldlM_append]
  cases xs.foldlM (fun acc x => removeOneF x acc) ss <;> rfl

theorem removeRepF_eq : ∀ (m : Nat) (l ss : List (D y)),
    removeRepF m l ss = removeAllF (List.replicate m l).flatten ss
  | 0, _, _ => rfl
  | m + 1, l, ss => by
    rw [removeRepF, List.replicate_succ, List.flatten_cons, removeAllF_append]
    cases removeAllF l ss with
    | none => rfl
    | some ss' => simp only [Option.bind_some, removeRepF_eq m l ss']

/-- The factors the bound variables among `groups` stand for (`factors`, as
many times as the variable's multiplicity), removed from `ss`. -/
def removeBoundF (f : Nat) (σ : Sb y) : List (Nat × Nat) → List (D y) → Option (List (D y))
  | [], ss => some ss
  | (x, m) :: more, ss => match σ.getD x none with
    | none => removeBoundF f σ more ss
    | some b => match removeRepF m (factors f b) ss with
      | some ss => removeBoundF f σ more ss
      | none => none

theorem removeBoundF_eq (f : Nat) (σ : Sb y) : ∀ (groups : List (Nat × Nat)) (ss : List (D y)),
    removeBoundF f σ groups ss =
      removeAllF ((groups.filter fun (x, _) => (σ.getD x none).isSome).flatMap fun (x, m) =>
        (List.replicate m (factors f ((σ.getD x none).getD (.var 0)))).flatten) ss
  | [], _ => rfl
  | (x, m) :: more, ss => by
    rw [removeBoundF]
    cases hx : σ.getD x none with
    | none => simp only [List.filter_cons, hx, Option.isSome_none, removeBoundF_eq f σ more ss]; rfl
    | some b =>
      simp only [List.filter_cons, hx, Option.isSome_some, ite_true, List.flatMap_cons, removeAllF_append,
        Option.getD_some, ← removeRepF_eq]
      cases removeRepF m (factors f b) ss with
      | none => rfl
      | some ss' => simp only [Option.bind_some, removeBoundF_eq f σ more ss']

/-- `List.replicate j e ++ l`, built by putting `e` in front of `l` `j` times. -/
def repOnto {α : Type} : Nat → α → List α → List α
  | 0, _, l => l
  | j + 1, e, l => repOnto j e (e :: l)

theorem repOnto_eq {α : Type} : ∀ (j : Nat) (e : α) (l : List α), repOnto j e l = List.replicate j e ++ l
  | 0, _, _ => rfl
  | j + 1, e, l => by
    rw [repOnto, repOnto_eq j e (e :: l), List.replicate_succ', List.append_assoc]
    rfl

/-! ### The matcher -/

section
variable [Interrupt]

mutual
/-- `mt` with `beqD`. -/
def mtF {α : Type} (c : MC) : Nat → D y → D y → Sb y → (Sb y → Option α) → Option α
  | 0, _, _, _, _ => none
  | n + 1, pt, t, σ, k =>
    match pt with
    | .var i =>
      match σ.getD i none with
      | some b => if beqD b t then k σ else none
      | none => if fits c i t then k (σ.set! i (some t)) else none
    | .atom a => match t with
      | .atom b => if a == b then k σ else none
      | _ => none
    | .free f ps => match t with
      | .free g ts => if f == g && ps.length == ts.length then mtListF c n ps ts σ k else none
      | _ => none
    | .comm f a b => match t with
      | .comm g u v =>
        if f == g then
          (mtF c n a u σ fun σ => mtF c n b v σ k) <|> (mtF c n a v σ fun σ => mtF c n b u σ k)
        else none
      | _ => none
    | .ac f ps => match t with
      | .ac g ts =>
        if f == g && acFits ps ts then macF c n f ps ts σ false (fun σ rest => if rest.isEmpty then k σ else none)
        else none
      | _ => none

/-- `mtList` with `mtF`, a variable or an atom matched in place: its match is
`mtF`'s without the continuation built for the rest of the list. -/
def mtListF {α : Type} (c : MC) : Nat → List (D y) → List (D y) → Sb y → (Sb y → Option α) → Option α
  | 0, _, _, _, _ => none
  | n + 1, ps, ts, σ, k =>
    match ps, ts with
    | [], [] => k σ
    | .var i :: qs, t :: ts =>
      match n with
      | 0 => none
      | _ + 1 =>
        match σ.getD i none with
        | some b => if beqD b t then mtListF c n qs ts σ k else none
        | none => if fits c i t then mtListF c n qs ts (σ.set! i (some t)) k else none
    | .atom a :: qs, t :: ts =>
      match n with
      | 0 => none
      | _ + 1 =>
        match t with
        | .atom b => if a == b then mtListF c n qs ts σ k else none
        | _ => none
    | q :: qs, t :: ts => mtF c n q t σ fun σ => mtListF c n qs ts σ k
    | _, _ => none

/-- `mac` with `tryEachF` and `distributeF`, the first argument that is not a
variable found in one pass (`splitNonVar`) and the factors of the bound
variables removed without listing them (`removeBoundF`). -/
def macF {α : Type} (c : MC) : Nat → Nat → List (D y) → List (D y) → Sb y → Bool →
    (Sb y → List (D y) → Option α) → Option α
  | 0, _, _, _, _, _, _ => none
  | n + 1, f, ps, ss, σ, ext, k =>
    match splitNonVar ps with
    | some (q, rest) => tryEachF c n f q rest [] none ss σ ext k
    | none =>
      let groups := groupVars ps
      match removeBoundF f σ groups ss with
      | none => none
      | some ss' => distributeF c n f (groups.filter fun (x, _) => (σ.getD x none).isNone) ss' σ ext k

/-- `tryEach` with `beqD`. -/
def tryEachF {α : Type} (c : MC) : Nat → Nat → D y → List (D y) → List (D y) → Option (D y) →
    List (D y) → Sb y → Bool → (Sb y → List (D y) → Option α) → Option α
  | 0, _, _, _, _, _, _, _, _, _ => none
  | n + 1, f, q, rest, before, prev, ss, σ, ext, k =>
    match ss with
    | [] => none
    | s :: more =>
      Interrupt.guard none fun _ =>
      let skip := match prev with | some x => beqD x s | none => false
      if skip then tryEachF c n f q rest (s :: before) prev more σ ext k else
      (mtF c n q s σ fun σ' => macF c n f rest (before.reverseAux more) σ' ext k) <|>
        tryEachF c n f q rest (s :: before) (some s) more σ ext k

/-- `distribute` with `runsOfF`. -/
def distributeF {α : Type} (c : MC) : Nat → Nat → List (Nat × Nat) → List (D y) → Sb y → Bool →
    (Sb y → List (D y) → Option α) → Option α
  | 0, _, _, _, _, _, _ => none
  | n + 1, f, vars, ss, σ, ext, k =>
    match vars with
    | [] => if ss.isEmpty then k σ [] else if ext then k σ ss else none
    | (x, m) :: more =>
      chooseRunF c n f x m (more.isEmpty && !ext) more (runsOfF ss) [] [] 0 σ ext k

/-- `chooseRun` with `distributeF`, the choices so far kept reversed (`takenR`,
`leftR`), so that a choice is put in front of them instead of appended, one
copy at a time (`repOnto`). The last variable takes every remaining copy: the
counts it cannot take are passed over without asking the caller or trying
them, and once it has taken all, the larger counts are not tried. -/
def chooseRunF {α : Type} (c : MC) : Nat → Nat → Nat → Nat → Bool → List (Nat × Nat) →
    List (D y × Nat) → List (D y) → List (D y) → Nat → Sb y → Bool →
    (Sb y → List (D y) → Option α) → Option α
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => none
  | n + 1, f, x, m, last, more, rs, takenR, leftR, j, σ, ext, k =>
    match rs with
    | [] =>
      Interrupt.guard none fun _ =>
      if takenR.isEmpty then none else
      let taken := takenR.reverse
      let b : D y := match taken with | [t] => t | _ => .ac f taken
      if fits c x b then distributeF c n f more leftR.reverse (σ.set! x (some b)) ext k else none
    | (e, cnt) :: rest =>
      if last && j * m < cnt then chooseRunF c n f x m last more rs takenR leftR (j + 1) σ ext k
      else if last && 0 < m && j * m == cnt then
        chooseRunF c n f x m last more rest (repOnto j e takenR) leftR 0 σ ext k
      else
      Interrupt.guard none fun _ =>
      if j * m > cnt then none else
      let here : Option α :=
        if last && j * m != cnt then none
        else chooseRunF c n f x m last more rest (repOnto j e takenR) (repOnto (cnt - j * m) e leftR) 0 σ ext k
      here <|> chooseRunF c n f x m last more rs takenR leftR (j + 1) σ ext k
end

omit [Interrupt] in
/-- `chooseRun` finds nothing once the count exceeds the run. -/
theorem chooseRun_over [Interrupt] {α : Type} (c : MC) (n f x m : Nat) (last : Bool) (more : List (Nat × Nat))
    (e : D y) (cnt : Nat) (rest : List (D y × Nat)) (taken left : List (D y)) (j : Nat) (σ : Sb y) (ext : Bool)
    (k : Sb y → List (D y) → Option α) (h : cnt < j * m) :
    chooseRun c n f x m last more ((e, cnt) :: rest) taken left j σ ext k = none := by
  cases n with
  | zero => rfl
  | succ n => simp only [chooseRun, Interrupt.guard, show j * m > cnt from h, ite_true]

omit [Interrupt] in
/-- The last variable passes over a count that leaves copies of the run. -/
theorem chooseRun_skip [Interrupt] {α : Type} (c : MC) (n f x m : Nat) (more : List (Nat × Nat))
    (e : D y) (cnt : Nat) (rest : List (D y × Nat)) (taken left : List (D y)) (j : Nat) (σ : Sb y) (ext : Bool)
    (k : Sb y → List (D y) → Option α) (h : j * m < cnt) :
    chooseRun c (n + 1) f x m true more ((e, cnt) :: rest) taken left j σ ext k =
      chooseRun c n f x m true more ((e, cnt) :: rest) taken left (j + 1) σ ext k := by
  have h1 : ¬ j * m > cnt := by omega
  have h2 : (j * m != cnt) = true := by simp only [bne_iff_ne, ne_eq]; omega
  simp only [chooseRun, Interrupt.guard, h1, h2, ite_false, Bool.true_and, ite_true]
  rfl

omit [Interrupt] in
/-- The last variable that takes every copy of the run tries no larger count. -/
theorem chooseRun_exact [Interrupt] {α : Type} (c : MC) (n f x m : Nat) (more : List (Nat × Nat))
    (e : D y) (cnt : Nat) (rest : List (D y × Nat)) (taken left : List (D y)) (j : Nat) (σ : Sb y) (ext : Bool)
    (k : Sb y → List (D y) → Option α) (hm : 0 < m) (h : j * m = cnt) :
    chooseRun c (n + 1) f x m true more ((e, cnt) :: rest) taken left j σ ext k =
      chooseRun c n f x m true more rest (taken ++ List.replicate j e) left 0 σ ext k := by
  subst h
  have h3 : j * m < (j + 1) * m := by rw [Nat.succ_mul]; omega
  rw [chooseRun]
  simp only [Interrupt.guard, gt_iff_lt, Nat.lt_irrefl, ite_false, bne_self_eq_false, Bool.true_and,
    Bool.false_eq_true, chooseRun_over c n f x m true more e (j * m) rest taken left (j + 1) σ ext k h3,
    Nat.sub_self, List.replicate_zero, List.append_nil]
  cases chooseRun c n f x m true more rest (taken ++ List.replicate j e) left 0 σ ext k <;> rfl

/-- One step of `mtList` on two nonempty lists. -/
theorem mtList_cons {α : Type} (c : MC) (n : Nat) (q : D y) (qs : List (D y)) (t : D y) (ts : List (D y))
    (σ : Sb y) (k : Sb y → Option α) :
    mtList c (n + 1) (q :: qs) (t :: ts) σ k = mt c n q t σ (fun σ => mtList c n qs ts σ k) := rfl

/-- One step of `mt` on a variable. -/
theorem mt_var {α : Type} (c : MC) (n i : Nat) (t : D y) (σ : Sb y) (k : Sb y → Option α) :
    mt c (n + 1) (.var i) t σ k = match σ.getD i none with
      | some b => if Dag.beq b t then k σ else none
      | none => if fits c i t then k (σ.set! i (some t)) else none := rfl

/-- One step of `mt` on an atom. -/
theorem mt_atom {α : Type} (c : MC) (n : Nat) (a : Nat) (t : D y) (σ : Sb y) (k : Sb y → Option α) :
    mt c (n + 1) (.atom a) t σ k = match t with
      | .atom b => if a == b then k σ else none
      | _ => none := by
  cases t <;> rfl

/-- One step of `mtListF` at a variable. -/
theorem mtListF_var {α : Type} (c : MC) (n i : Nat) (qs : List (D y)) (t : D y) (ts : List (D y))
    (σ : Sb y) (k : Sb y → Option α) :
    mtListF c (n + 1 + 1) (.var i :: qs) (t :: ts) σ k = match σ.getD i none with
      | some b => if beqD b t then mtListF c (n + 1) qs ts σ k else none
      | none => if fits c i t then mtListF c (n + 1) qs ts (σ.set! i (some t)) k else none := rfl

/-- One step of `mtListF` at an atom. -/
theorem mtListF_atom {α : Type} (c : MC) (n a : Nat) (qs : List (D y)) (t : D y) (ts : List (D y))
    (σ : Sb y) (k : Sb y → Option α) :
    mtListF c (n + 1 + 1) (.atom a :: qs) (t :: ts) σ k = match t with
      | .atom b => if a == b then mtListF c (n + 1) qs ts σ k else none
      | _ => none := by
  cases t <;> rfl

/-- The copies of the matcher are the matcher, at every fuel. -/
theorem matchF_eq : ∀ (n : Nat),
    (∀ {α : Type} (c : MC) (pt t : D y) (σ : Sb y) (k : Sb y → Option α), mtF c n pt t σ k = mt c n pt t σ k) ∧
    (∀ {α : Type} (c : MC) (ps ts : List (D y)) (σ : Sb y) (k : Sb y → Option α),
      mtListF c n ps ts σ k = mtList c n ps ts σ k) ∧
    (∀ {α : Type} (c : MC) (f : Nat) (ps ss : List (D y)) (σ : Sb y) (ext : Bool)
      (k : Sb y → List (D y) → Option α), macF c n f ps ss σ ext k = mac c n f ps ss σ ext k) ∧
    (∀ {α : Type} (c : MC) (f : Nat) (q : D y) (rest before : List (D y)) (prev : Option (D y))
      (ss : List (D y)) (σ : Sb y) (ext : Bool) (k : Sb y → List (D y) → Option α),
      tryEachF c n f q rest before prev ss σ ext k = tryEach c n f q rest before prev ss σ ext k) ∧
    (∀ {α : Type} (c : MC) (f : Nat) (vars : List (Nat × Nat)) (ss : List (D y)) (σ : Sb y) (ext : Bool)
      (k : Sb y → List (D y) → Option α), distributeF c n f vars ss σ ext k = distribute c n f vars ss σ ext k) ∧
    (∀ {α : Type} (c : MC) (f x m : Nat) (last : Bool) (more : List (Nat × Nat)) (rs : List (D y × Nat))
      (taken left : List (D y)) (j : Nat) (σ : Sb y) (ext : Bool) (k : Sb y → List (D y) → Option α),
      chooseRunF c n f x m last more rs taken left j σ ext k =
        chooseRun c n f x m last more rs taken.reverse left.reverse j σ ext k)
  | 0 => ⟨by intros; simp only [mtF, mt], by intros; simp only [mtListF, mtList],
      by intros; simp only [macF, mac], by intros; simp only [tryEachF, tryEach],
      by intros; simp only [distributeF, distribute], by intros; simp only [chooseRunF, chooseRun]⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := matchF_eq n
    refine ⟨fun c pt t σ k => ?_, fun c ps ts σ k => ?_, fun c f ps ss σ ext k => ?_,
      fun c f q rest before prev ss σ ext k => ?_, fun c f vars ss σ ext k => ?_,
      fun c f x m last more rs taken left j σ ext k => ?_⟩
    · simp only [mtF, mt, beqD_eq, h1, h2, h3] <;> rfl
    · match ps, ts with
      | [], [] => simp only [mtListF, mtList]
      | [], _ :: _ | _ :: _, [] => simp only [mtListF, mtList]
      | .var i :: qs, t :: ts =>
        cases n with
        | zero => simp only [mtListF, mtList, mt]
        | succ m => rw [mtListF_var, mtList_cons, mt_var]; simp only [h2, beqD_eq]
      | .atom a :: qs, t :: ts =>
        cases n with
        | zero => simp only [mtListF, mtList, mt]
        | succ m => rw [mtListF_atom, mtList_cons, mt_atom]; simp only [h2]
      | .free _ _ :: qs, t :: ts | .comm _ _ _ :: qs, t :: ts | .ac _ _ :: qs, t :: ts =>
        simp only [mtListF, mtList, h1, h2]
    · rw [macF, mac, splitNonVar_eq]
      cases ps.findIdx? (fun d => !isVar d) with
      | some i => simp only [h4]
      | none => simp only [removeBoundF_eq, removeAllF_eq, h5] <;> rfl
    · simp only [tryEachF, tryEach, beqD_eq, h1, h3, h4] <;> rfl
    · simp only [distributeF, distribute, runsOfF_eq, h6, List.reverse_nil] <;> rfl
    · match rs with
      | [] =>
        simp only [chooseRunF, chooseRun, h5, List.isEmpty_reverse] <;> rfl
      | (e, cnt) :: rest =>
        by_cases hs : (last && decide (j * m < cnt)) = true
        · obtain ⟨rfl, hj⟩ : last = true ∧ j * m < cnt := by simpa using hs
          rw [chooseRunF]; simp only [hs, ↓reduceIte]; rw [h6, chooseRun_skip c n f x m more e cnt rest _ _ j σ ext k hj]
        · by_cases hx : (last && decide (0 < m) && j * m == cnt) = true
          · obtain ⟨⟨rfl, hm⟩, hj⟩ : (last = true ∧ 0 < m) ∧ j * m = cnt := by simpa using hx
            rw [chooseRunF]; simp only [hs, hx, Bool.false_eq_true, ↓reduceIte]
            rw [h6, chooseRun_exact c n f x m more e cnt rest _ _ j σ ext k hm hj]
            simp only [repOnto_eq, List.reverse_append, List.reverse_replicate]
          · rw [chooseRunF]; simp only [hs, hx, Bool.false_eq_true]
            simp only [chooseRun, h6, repOnto_eq, List.reverse_append, List.reverse_replicate] <;> rfl

theorem mtListF_eq {α : Type} (c : MC) (n : Nat) (ps ts : List (D y)) (σ : Sb y) (k : Sb y → Option α) :
    mtListF c n ps ts σ k = mtList c n ps ts σ k := (matchF_eq n).2.1 c ps ts σ k

theorem macF_eq {α : Type} (c : MC) (n f : Nat) (ps ss : List (D y)) (σ : Sb y) (ext : Bool)
    (k : Sb y → List (D y) → Option α) : macF c n f ps ss σ ext k = mac c n f ps ss σ ext k :=
  (matchF_eq n).2.2.1 c f ps ss σ ext k

theorem mtF_eq {α : Type} (c : MC) (n : Nat) (pt t : D y) (σ : Sb y) (k : Sb y → Option α) :
    mtF c n pt t σ k = mt c n pt t σ k := (matchF_eq n).1 c pt t σ k

/-- `mtop` with `macF` and `mtF`. -/
def mtopF (c : MC) (nv : Nat) (lhs t : D y) : Option (Sb y × List (D y)) :=
  let σ0 : Sb y := Array.replicate nv none
  match lhs, t with
  | .ac f ps, .ac g ts =>
    if f == g && acFits ps ts then macF c matchFuel f ps ts σ0 true (fun σ rest => some (σ, rest)) else none
  | _, _ => if quick lhs t then mtF c matchFuel lhs t σ0 (fun σ => some (σ, [])) else none

theorem mtopF_eq (c : MC) (nv : Nat) (lhs t : D y) : mtopF c nv lhs t = mtop c nv lhs t := by
  simp only [mtopF, mtop, macF_eq, mtF_eq] <;> rfl

end

/-! ### Subsumption of tuples -/

/-- `assignVars` with `beqD`. -/
def assignVarsF (c : MC) (b : Tuple y) : List (Nat × Nat) → Sb y → Option (Sb y)
  | [], σ => some σ
  | (i, v) :: more, σ =>
    let t := b.items.getD i (.var 0)
    match σ.getD v none with
    | some u => if beqD u t then assignVarsF c b more σ else none
    | none => if fits c v t then assignVarsF c b more (σ.set! v (some t)) else none

theorem assignVarsF_eq (c : MC) (b : Tuple y) :
    ∀ (l : List (Nat × Nat)) (σ : Sb y), assignVarsF c b l σ = assignVars c b l σ
  | [], _ => rfl
  | (i, v) :: more, σ => by simp only [assignVarsF, assignVars, beqD_eq, assignVarsF_eq c b more] <;> rfl

/-- `varsAgree` with `beqD`. -/
def varsAgreeF (a b : Tuple y) : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | (i, v) :: more, seen =>
    match seen.find? (·.1 == v) with
    | some (_, j) => beqD (b.items.getD j (.var 0)) (b.items.getD i (.var 0)) && varsAgreeF a b more seen
    | none =>
      (b.ms.getD i .kind).le (MS.ofSort (a.sorts.getD v .msg)) && varsAgreeF a b more ((v, i) :: seen)

theorem varsAgreeF_eq (a b : Tuple y) :
    ∀ (l seen : List (Nat × Nat)), varsAgreeF a b l seen = varsAgree a b l seen
  | [], _ => rfl
  | (i, v) :: more, seen => by simp only [varsAgreeF, varsAgree, beqD_eq, varsAgreeF_eq a b more] <;> rfl

/-- The fold of `mtDet` over the argument pairs of two free nodes, `g` for
`mtDet` at the fuel of the arguments, without listing the pairs. -/
def detListF (g : D y → D y → Sb y → Det y) : List (D y) → List (D y) → Sb y → Det y
  | p :: ps, s :: ss, σ => match g p s σ with
    | .ok σ => detListF g ps ss σ
    | other => other
  | _, _, σ => .ok σ

theorem detFold_stuck (g : D y → D y → Sb y → Det y) (d : Det y) (hd : ∀ σ, d ≠ .ok σ) :
    ∀ (l : List (D y × D y)), l.foldl (fun acc (p, s) => match acc with
      | .ok σ => g p s σ
      | other => other) d = d
  | [] => rfl
  | _ :: l => by
    cases d with
    | ok σ => exact absurd rfl (hd σ)
    | fail => exact detFold_stuck g .fail hd l
    | unknown => exact detFold_stuck g .unknown hd l

theorem detListF_eq (g : D y → D y → Sb y → Det y) : ∀ (ps ss : List (D y)) (σ : Sb y),
    detListF g ps ss σ = (ps.zip ss).foldl (fun acc (p, s) => match acc with
      | .ok σ => g p s σ
      | other => other) (.ok σ)
  | p :: ps, s :: ss, σ => by
    rw [detListF, List.zip_cons_cons, List.foldl_cons]
    dsimp only
    cases g p s σ with
    | ok σ' => exact detListF_eq g ps ss σ'
    | fail => exact (detFold_stuck g .fail (fun _ h => by cases h) _).symm
    | unknown => exact (detFold_stuck g .unknown (fun _ h => by cases h) _).symm
  | [], _, _ => by simp [detListF]
  | _ :: _, [], _ => by simp [detListF]

/-- `runs.flatMap fun (e, k) => List.replicate (k / m) e`, without the copies. -/
def shareOfF (m : Nat) : List (D y × Nat) → List (D y)
  | [] => []
  | (e, k) :: rs => repOnto (k / m) e (shareOfF m rs)

theorem shareOfF_eq (m : Nat) : ∀ (rs : List (D y × Nat)),
    shareOfF m rs = rs.flatMap fun (e, k) => List.replicate (k / m) e
  | [] => rfl
  | (e, k) :: rs => by rw [shareOfF, repOnto_eq, shareOfF_eq m rs, List.flatMap_cons]

/-- `mtDet` with `beqD`, `runsOfF`, the arguments of free nodes folded by
`detListF`, and the factors of the bound variables of an AC pattern removed
by `removeBoundF`. -/
def mtDetF (c : MC) : Nat → D y → D y → Sb y → Det y
  | 0, _, _, _ => .unknown
  | n + 1, pt, t, σ =>
    match pt, t with
    | .var i, t =>
      match σ.getD i none with
      | some b => if beqD b t then .ok σ else .fail
      | none => if fits c i t then .ok (σ.set! i (some t)) else .fail
    | .atom a, .atom b => if a == b then .ok σ else .fail
    | .free f ps, .free g ts =>
      if f != g || ps.length != ts.length then .fail else
      detListF (mtDetF c n) ps ts σ
    | .ac f ps, .ac g ts =>
      if f != g then .fail else
      if !ps.all isVar then .unknown else
      let groups := groupVars ps
      let unbound := groups.filter fun (x, _) => (σ.getD x none).isNone
      match removeBoundF f σ groups ts, unbound with
      | none, _ => .fail
      | some [], [] => .ok σ
      | some _, [] => .fail
      | some left, [(x, m)] =>
        let runs := runsOfF left
        if left.isEmpty || !runs.all (fun (_, k) => k % m == 0) then .fail else
        let taken := shareOfF m runs
        let b : D y := match taken with | [t] => t | _ => .ac f taken
        if fits c x b then .ok (σ.set! x (some b)) else .fail
      | some _, _ => .unknown
    | .comm _ _ _, .comm _ _ _ => .unknown
    | _, _ => .fail

theorem mtDetF_eq (c : MC) : ∀ (n : Nat) (pt t : D y) (σ : Sb y), mtDetF c n pt t σ = mtDet c n pt t σ
  | 0, _, _, _ => rfl
  | n + 1, pt, t, σ => by
    have ih : ∀ (pt t : D y) (σ : Sb y), mtDetF c n pt t σ = mtDet c n pt t σ := mtDetF_eq c n
    have hg : mtDetF c n = mtDet c n := funext fun pt => funext fun t => funext fun σ => ih pt t σ
    simp only [mtDetF, mtDet, beqD_eq, detListF_eq, removeBoundF_eq, removeAllF_eq, runsOfF_eq, shareOfF_eq, hg] <;>
      rfl

section
variable [Interrupt]

/-- `Tuple.witness` with the copies above. -/
def Tuple.witnessF (a b : Tuple y) : Option (Sb y) :=
  if !(a.items.size == b.items.size &&
    a.keyed.all (fun (i, k) => k == b.keys.getD i 0) &&
    (b.msgOk || a.linMsg.all fun i => (b.ms.getD i .kind).le .msg) &&
    a.linSorted.all (fun (i, s) => (b.ms.getD i .kind).le s)) then none else
  let one := fun (σ : Sb y) (i : Nat) =>
    match a.items.getD i (.var 0) with
    | .var v => σ.set! v (some (b.items.getD i (.var 0)))
    | _ => σ
  let linear := fun (σ : Sb y) => a.linSorted.foldl (fun σ p => one σ p.1) (a.linMsg.foldl one σ)
  if a.rest.isEmpty then
    if varsAgreeF a b a.vars [] then
      some (linear (a.vars.foldl (fun σ (i, v) => σ.set! v (some (b.items.getD i (.var 0))))
        (Array.replicate a.sorts.size none)))
    else none
  else
  if !a.rest.all (fun i => quick (a.items.getD i (.var 0)) (b.items.getD i (.var 0))) then none else
  let c : MC := { psort := (a.sorts.getD · .msg), ssort := (b.sorts.getD · .msg) }
  match assignVarsF c b a.vars (Array.replicate a.sorts.size none) with
  | none => none
  | some σ =>
    let (det, deferred) := a.rest.foldl (fun (acc, deferred) i => match acc with
      | some σ =>
        match mtDetF c matchFuel (a.items.getD i (.var 0)) (b.items.getD i (.var 0)) σ with
        | .ok σ => (some σ, deferred)
        | .fail => (none, deferred)
        | .unknown => (some σ, i :: deferred)
      | none => (none, deferred)) (some σ, [])
    match det with
    | none => none
    | some σ =>
      if deferred.isEmpty then some (linear σ) else
      (mtListF c matchFuel (deferred.map (a.items.getD · (.var 0))) (deferred.map (b.items.getD · (.var 0))) σ
        (fun σ => some σ)).map linear

theorem Tuple.witnessF_eq (a b : Tuple y) : a.witnessF b = a.witness b := by
  simp only [Tuple.witnessF, Tuple.witness, varsAgreeF_eq, assignVarsF_eq, mtDetF_eq, mtListF_eq,
    List.foldl_append, List.foldl_map] <;> rfl

end

mutual
/-- `instEq` with `beqD`. -/
def instEqF (σ : Sb y) : Nat → D y → D y → Bool
  | 0, _, _ => false
  | _ + 1, .var i, t => match σ.getD i none with
    | some b => beqD b t
    | none => false
  | _ + 1, .atom a, .atom b => a == b
  | n + 1, .free f ps, .free g ts => f == g && instEqsF σ n ps ts
  | n + 1, .comm f a b, .comm g c d =>
    f == g && ((instEqF σ n a c && instEqF σ n b d) || (instEqF σ n a d && instEqF σ n b c))
  | n + 1, .ac f ps, .ac g ts => f == g && partsEqF σ n (ps.flatMap (partOf σ f)) ts
  | _ + 1, _, _ => false

/-- `instEqs` with `instEqF`. -/
def instEqsF (σ : Sb y) : Nat → List (D y) → List (D y) → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, p :: ps, t :: ts => instEqF σ n p t && instEqsF σ n ps ts
  | _ + 1, _, _ => false

/-- `partsEq` with `takeEqF`. -/
def partsEqF (σ : Sb y) : Nat → List (Part y) → List (D y) → Bool
  | 0, _, _ => false
  | _ + 1, [], ts => ts.isEmpty
  | n + 1, q :: qs, ts =>
    match takeEqF σ n q ts with
    | some rest => partsEqF σ n qs rest
    | none => false

/-- `takeEq` with `instEqF` and `beqD`. -/
def takeEqF (σ : Sb y) : Nat → Part y → List (D y) → Option (List (D y))
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, q, t :: ts =>
    let hit := match q with
      | .pat p => instEqF σ n p t
      | .dag d => beqD d t
    if hit then some ts else (takeEqF σ n q ts).map (t :: ·)
end

theorem instEqF_eq (σ : Sb y) : ∀ (n : Nat),
    (∀ (p t : D y), instEqF σ n p t = instEq σ n p t) ∧
    (∀ (ps ts : List (D y)), instEqsF σ n ps ts = instEqs σ n ps ts) ∧
    (∀ (qs : List (Part y)) (ts : List (D y)), partsEqF σ n qs ts = partsEq σ n qs ts) ∧
    (∀ (q : Part y) (ts : List (D y)), takeEqF σ n q ts = takeEq σ n q ts)
  | 0 => ⟨fun _ _ => by simp only [instEqF, instEq], fun _ _ => by simp only [instEqsF, instEqs],
      fun _ _ => by simp only [partsEqF, partsEq], fun _ _ => by simp only [takeEqF, takeEq]⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := instEqF_eq σ n
    refine ⟨fun p t => ?_, fun ps ts => ?_, fun qs ts => ?_, fun q ts => ?_⟩
    · cases p <;> cases t <;> simp only [instEqF, instEq, beqD_eq, h1, h2, h3] <;> rfl
    · cases ps <;> cases ts <;> simp only [instEqsF, instEqs, h1, h2] <;> rfl
    · cases qs <;> simp only [partsEqF, partsEq, h3, h4] <;> rfl
    · cases ts with
      | nil => simp only [takeEqF, takeEq] <;> rfl
      | cons t ts =>
        cases q <;> simp only [takeEqF, takeEq, beqD_eq, h1, h4] <;> rfl

/-- `instIs` with the copies above. -/
def instIsF (r : Ranks (Sig y)) (so : Nat → Option SortId) (σ : Sb y) (p t : D y) : Bool :=
  instEqF σ (sizeD p + sizeD t + 1) p t ||
    (allVarsD (fun i => (σ.getD i none).isSome) p && beqD (norm r so (instOf σ p)) t)

theorem instIsF_eq (r : Ranks (Sig y)) (so : Nat → Option SortId) (σ : Sb y) (p t : D y) :
    instIsF r so σ p t = instIs r so σ p t := by
  simp only [instIsF, instIs, (instEqF_eq σ _).1, sizeD_eq, allVarsD_eq, beqD_eq] <;> rfl

/-- `checkFrom` with `instIsF`. -/
def checkFromF (r : Ranks (Sig y)) (so : Nat → Option SortId) (σ : Sb y) (ps ts : Array (D y)) (i : Nat) :
    Bool :=
  if h : i < ps.size then
    instIsF r so σ ps[i] (ts.getD i (.var 0)) && checkFromF r so σ ps ts (i + 1)
  else true
termination_by ps.size - i

theorem checkFromF_eq (r : Ranks (Sig y)) (so : Nat → Option SortId) (σ : Sb y) (ps ts : Array (D y)) :
    ∀ (k i : Nat), ps.size - i = k → checkFromF r so σ ps ts i = checkFrom r so σ ps ts i
  | 0, i, hk => by
    rw [checkFromF, checkFrom]
    have : ¬ i < ps.size := by omega
    simp only [this, dite_false] <;> rfl
  | k + 1, i, hk => by
    rw [checkFromF, checkFrom]
    have h : i < ps.size := by omega
    simp only [h, dite_true, instIsF_eq, checkFromF_eq r so σ ps ts k (i + 1) (by omega)] <;> rfl

/-- `checkInst` with `checkFromF`. -/
def checkInstF (r : Ranks (Sig y)) (so : Nat → Option SortId) (c : MC) (σ : Sb y) (ps ts : Array (D y)) :
    Bool :=
  ps.size == ts.size && fitsAll c σ && checkFromF r so σ ps ts 0

theorem checkInstF_eq (r : Ranks (Sig y)) (so : Nat → Option SortId) (c : MC) (σ : Sb y) (ps ts : Array (D y)) :
    checkInstF r so c σ ps ts = checkInst r so c σ ps ts := by
  simp only [checkInstF, checkInst, checkFromF_eq r so σ ps ts _ 0 rfl] <;> rfl

section
variable [Interrupt]

/-- `Tuple.subsumesChecked` with `Tuple.witnessF` and `checkInstF`. -/
def Tuple.subsumesCheckedFast (r : Ranks (Sig y)) (a b : Tuple y) : Bool :=
  match a.witnessF b with
  | some σ =>
    checkInstF r (fun j => b.sorts[j]?) { psort := (a.sorts.getD · .msg), ssort := (b.sorts.getD · .msg) } σ
      a.items b.items
  | none => false

theorem Tuple.subsumesCheckedFast_eq (r : Ranks (Sig y)) (a b : Tuple y) :
    a.subsumesCheckedFast r b = a.subsumesChecked r b := by
  simp only [Tuple.subsumesCheckedFast, Tuple.subsumesChecked, Tuple.witnessF_eq, checkInstF_eq] <;> rfl

end

end TamarinAlgebra.MaudeVariants
