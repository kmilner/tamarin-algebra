import TamarinAlgebra.Maude.Variants.MaudeVariantsFastMatch
import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrow

/-!
# Reduction and reducibility of the narrowing step, compiled faster

Copies of the reduction and the reducibility test of
`TamarinAlgebra.Maude.Variants.MaudeVariantsNarrow` that call the copies of the matcher of
`TamarinAlgebra.Maude.Variants.MaudeVariantsFastMatch` and `normG`, the normal form `norm` written
for any signature, so that the compiled code builds the signature `Sig y` once
per normal form instead of once per node. Each copy is proved equal to its
original.
-/
namespace TamarinAlgebra.MaudeVariants
open TamarinAlgebra MaudeUnify

/-! ### The normal form for any signature -/

section
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- `norm`, for any signature. -/
def normG (r : Ranks s) (so : Nat → Option SortId) : Dag s → Dag s
  | .free f args => .free f (args.attach.map fun ⟨d, _⟩ => normG r so d)
  | .comm f a b => Dag.mkComm r so f (normG r so a) (normG r so b)
  | .ac f args => .ac f (Dag.normAC r so f (args.attach.map fun ⟨d, _⟩ => normG r so d))
  | d => d

end

variable {y : Syms}

theorem normG_eq (r : Ranks (Sig y)) (so : Nat → Option SortId) : ∀ (d : D y), normG r so d = norm r so d
  | .var _ => by simp only [normG, norm] <;> rfl
  | .atom _ => by simp only [normG, norm] <;> rfl
  | .free f args => by
    simp only [normG, norm]
    congr 1; congr 1; funext ⟨d, _⟩; exact normG_eq r so d
  | .comm f a b => by simp only [normG, norm, normG_eq r so a, normG_eq r so b] <;> rfl
  | .ac f args => by
    simp only [normG, norm]
    congr 2; congr 1; funext ⟨d, _⟩; exact normG_eq r so d

/-- `norm` on the dags of the generator, through `normG`. -/
def normF (r : Ranks (Sig y)) (so : Nat → Option SortId) (d : D y) : D y := normG r so d

theorem normF_eq (r : Ranks (Sig y)) (so : Nat → Option SortId) (d : D y) : normF r so d = norm r so d :=
  normG_eq r so d

section
variable [Interrupt]

/-! ### Reducibility -/

/-- `topIs` with `allVarsD`, `beqD` and `normF`. -/
def topIsF (th : Theory y) (vs : Nat → SortId) (e : Eqn y) (σ : Sb y) (rest : List (D y)) (t : D y) : Bool :=
  (allVarsD (fun i => match σ.getD i none with
    | some b => fitsW (e.mc vs) i b
    | none => false) e.lhs) &&
  let i := topInst e σ rest t
  beqD i t || beqD (normF th.vr (fun i => some (vs i)) i) t

omit [Interrupt] in
theorem topIsF_eq (th : Theory y) (vs : Nat → SortId) (e : Eqn y) (σ : Sb y) (rest : List (D y)) (t : D y) :
    topIsF th vs e σ rest t = topIs th vs e σ rest t := by
  simp only [topIsF, topIs, allVarsD_eq, beqD_eq, normF_eq] <;> rfl

/-- `checkTop` with `topIsF`. -/
def checkTopF (th : Theory y) (vs : Nat → SortId) (e : Eqn y) (σ : Sb y) (rest : List (D y)) (t : D y) : Bool :=
  !th.checked || topIsF th vs e σ rest t

omit [Interrupt] in
theorem checkTopF_eq (th : Theory y) (vs : Nat → SortId) (e : Eqn y) (σ : Sb y) (rest : List (D y)) (t : D y) :
    checkTopF th vs e σ rest t = checkTop th vs e σ rest t := by
  simp only [checkTopF, checkTop, topIsF_eq] <;> rfl

/-- `reducibleTop` with `mtopF` and `checkTopF`. -/
def reducibleTopF (th : Theory y) (vs : Nat → SortId) (t : D y) : Bool :=
  (th.at (topKey t)).any fun e => match mtopF (e.mc vs) e.sorts.size e.lhs t with
    | some (σ, rest) => checkTopF th vs e σ rest t
    | none => false

theorem reducibleTopF_eq (th : Theory y) (vs : Nat → SortId) (t : D y) :
    reducibleTopF th vs t = reducibleTop th vs t := by
  simp only [reducibleTopF, reducibleTop, mtopF_eq, checkTopF_eq] <;> rfl

/-- `reducible` with `reducibleTopF`. -/
def reducibleF (th : Theory y) (vs : Nat → SortId) : D y → Bool
  | .var _ => false
  | .atom _ => false
  | .free f args => args.attach.any (fun ⟨d, _⟩ => reducibleF th vs d) || reducibleTopF th vs (.free f args)
  | .comm f a b => reducibleF th vs a || reducibleF th vs b || reducibleTopF th vs (.comm f a b)
  | .ac f args => args.attach.any (fun ⟨d, _⟩ => reducibleF th vs d) || reducibleTopF th vs (.ac f args)

theorem reducibleF_eq (th : Theory y) (vs : Nat → SortId) : ∀ (t : D y), reducibleF th vs t = reducible th vs t
  | .var _ => by simp only [reducibleF, reducible] <;> rfl
  | .atom _ => by simp only [reducibleF, reducible] <;> rfl
  | .free f args => by
    simp only [reducibleF, reducible, reducibleTopF_eq]
    congr 1; congr 1; funext ⟨d, _⟩; exact reducibleF_eq th vs d
  | .comm f a b => by simp only [reducibleF, reducible, reducibleTopF_eq, reducibleF_eq th vs a, reducibleF_eq th vs b] <;> rfl
  | .ac f args => by
    simp only [reducibleF, reducible, reducibleTopF_eq]
    congr 1; congr 1; funext ⟨d, _⟩; exact reducibleF_eq th vs d

/-- `reducibleC` with `reducibleF`. -/
def reducibleCF (th : Theory y) (vs : Nat → SortId) (t : D y) : Bool :=
  reducibleF th vs t && (!th.checked || wfD t)

theorem reducibleCF_eq (th : Theory y) (vs : Nat → SortId) (t : D y) : reducibleCF th vs t = reducibleC th vs t := by
  simp only [reducibleCF, reducibleC, reducibleF_eq] <;> rfl

/-- `reducibleMemo` with `reducibleCF`. -/
def reducibleMemoF (th : Theory y) (vs : Nat → SortId) (t : D y)
    (memo : Std.HashMap (RKey y) Bool) : Bool × Std.HashMap (RKey y) Bool :=
  match t with
  | .var _ | .atom _ => (false, memo)
  | _ =>
    let order := dfsVars #[] t
    let slotOf : Std.HashMap Nat Nat := order.zipIdx.foldl (fun m (v, j) => m.insert v j) {}
    let key : RKey y := { node := rename (slotOf.getD · 0) t, sorts := order.map vs }
    match memo.get? key with
    | some r => (r, memo)
    | none => let r := reducibleCF th vs t; (r, memo.insert key r)

theorem reducibleMemoF_eq (th : Theory y) (vs : Nat → SortId) (t : D y) (memo : Std.HashMap (RKey y) Bool) :
    reducibleMemoF th vs t memo = reducibleMemo th vs t memo := by
  simp only [reducibleMemoF, reducibleMemo, reducibleCF_eq] <;> rfl

/-! ### Reduction -/

/-- `rewriteTop` with `mtopF`, `checkTopF` and `normF`. -/
def rewriteTopF (th : Theory y) (vs : Nat → SortId) (t : D y) : Option (D y) :=
  (th.at (topKey t)).findSome? fun e =>
    ((mtopF (e.mc vs) e.sorts.size e.lhs t).filter fun (σ, rest) => checkTopF th vs e σ rest t).map fun (σ, rest) =>
      let rhs := subst (fun i => (σ.getD i none).getD (.var 0)) e.rhs
      let res : D y := match rest, t with
        | [], _ => rhs
        | _ :: _, .ac f _ => .ac f (rhs :: rest)
        | _, _ => rhs
      normF th.rt.vranks (fun i => some (vs i)) res

theorem rewriteTopF_eq (th : Theory y) (vs : Nat → SortId) (t : D y) : rewriteTopF th vs t = rewriteTop th vs t := by
  simp only [rewriteTopF, rewriteTop, mtopF_eq, checkTopF_eq, normF_eq] <;> rfl

/-- `nf` with `rewriteTopF`. -/
def nfF (th : Theory y) (vs : Nat → SortId) : Nat → D y → Option (D y)
  | 0, _ => none
  | n + 1, t =>
    Interrupt.guard none fun _ =>
    let so := fun i => some (vs i)
    let r := th.rt.vranks
    let inner : Option (D y) := match t with
      | .free f args => (args.mapM (nfF th vs n)).map fun as => .free f as
      | .comm f a b => do
        let a' ← nfF th vs n a
        let b' ← nfF th vs n b
        pure (Dag.mkComm r so f a' b')
      | .ac f args => (args.mapM (nfF th vs n)).map fun as => .ac f (Dag.normAC r so f as)
      | d => some d
    inner.bind fun t' => match rewriteTopF th vs t' with
      | some u => nfF th vs n u
      | none => some t'

theorem nfF_eq (th : Theory y) (vs : Nat → SortId) : ∀ (n : Nat) (t : D y), nfF th vs n t = nf th vs n t
  | 0, _ => rfl
  | n + 1, t => by
    have ih : nfF th vs n = nf th vs n := funext (nfF_eq th vs n)
    simp only [nfF, nf, rewriteTopF_eq, ih] <;> rfl

/-- `instNf` with `nfF`, `rewriteTopF` and `normF`. -/
def instNfF (th : Theory y) (vs : Nat → SortId) (θ : Nat → D y) (bad : Nat → Bool) : Nat → D y → Option (D y)
  | 0, _ => none
  | n + 1, t =>
    if !touches bad t then some (normF th.rt.vranks (fun i => some (vs i)) (subst θ t)) else
    let so := fun i => some (vs i)
    let r := th.rt.vranks
    let inner : Option (D y) := match t with
      | .var i => some (θ i)
      | .free f args => (args.mapM (instNfF th vs θ bad n)).map fun as => .free f as
      | .comm f a b => do
        let a' ← instNfF th vs θ bad n a
        let b' ← instNfF th vs θ bad n b
        pure (Dag.mkComm r so f a' b')
      | .ac f args => (args.mapM (instNfF th vs θ bad n)).map fun as => .ac f (Dag.normAC r so f as)
      | d => some d
    inner.bind fun t' => match rewriteTopF th vs t' with
      | some u => nfF th vs n u
      | none => some t'

theorem instNfF_eq (th : Theory y) (vs : Nat → SortId) (θ : Nat → D y) (bad : Nat → Bool) :
    ∀ (n : Nat) (t : D y), instNfF th vs θ bad n t = instNf th vs θ bad n t
  | 0, _ => rfl
  | n + 1, t => by
    have ih : instNfF th vs θ bad n = instNf th vs θ bad n := funext (instNfF_eq th vs θ bad n)
    have hn : nfF th vs n = nf th vs n := funext (nfF_eq th vs n)
    simp only [instNfF, instNf, rewriteTopF_eq, normF_eq, ih, hn] <;> rfl

/-- `rebuildNf` with `instNfF`, `nfF` and `rewriteTopF`. -/
def rebuildNfF (th : Theory y) (vs : Nat → SortId) (θ : Nat → D y) (bad : Nat → Bool) (fuel : Nat)
    (t : D y) (path : List Nat) (repl : D y) : Option (D y) :=
  let so := fun i => some (vs i)
  let r := th.rt.vranks
  let top := fun (t' : D y) => match rewriteTopF th vs t' with
    | some u => nfF th vs fuel u
    | none => some t'
  match path with
  | [] => nfF th vs fuel repl
  | j :: rest =>
    match t with
    | .free f args =>
      (args.zipIdx.mapM fun (a, i) =>
        if i == j then rebuildNfF th vs θ bad fuel a rest repl else instNfF th vs θ bad fuel a).bind fun as =>
        top (.free f as)
    | .comm f a b => do
      let a' ← if j == 0 then rebuildNfF th vs θ bad fuel a rest repl else instNfF th vs θ bad fuel a
      let b' ← if j == 0 then instNfF th vs θ bad fuel b else rebuildNfF th vs θ bad fuel b rest repl
      top (Dag.mkComm r so f a' b')
    | .ac f args =>
      match (runsOf args)[j]? with
      | some (e, _) => do
        let others := (removeOne e args).getD args
        let e' ← rebuildNfF th vs θ bad fuel e rest repl
        let os ← others.mapM (instNfF th vs θ bad fuel)
        top (.ac f (Dag.normAC r so f (e' :: os)))
      | none => nfF th vs fuel (subst θ t)
    | d => nfF th vs fuel (subst θ d)

theorem rebuildNfF_eq (th : Theory y) (vs : Nat → SortId) (θ : Nat → D y) (bad : Nat → Bool) (fuel : Nat) :
    ∀ (path : List Nat) (t repl : D y),
      rebuildNfF th vs θ bad fuel t path repl = rebuildNf th vs θ bad fuel t path repl
  | [], t, repl => by simp only [rebuildNfF, rebuildNf, nfF_eq] <;> rfl
  | j :: rest, t, repl => by
    have ih : ∀ (t : D y), rebuildNfF th vs θ bad fuel t rest repl = rebuildNf th vs θ bad fuel t rest repl :=
      fun t => rebuildNfF_eq th vs θ bad fuel rest t repl
    have hi : instNfF th vs θ bad fuel = instNf th vs θ bad fuel := funext (instNfF_eq th vs θ bad fuel)
    have hn : nfF th vs fuel = nf th vs fuel := funext (nfF_eq th vs fuel)
    simp only [rebuildNfF, rebuildNf, rewriteTopF_eq, ih, hi, hn] <;> rfl

/-! ### The checks of a new variant -/

/-- The slots of `l` marked in `m`. -/
def markVars (m : Array Bool) (l : List Nat) : Array Bool := l.foldl (fun m v => m.setIfInBounds v true) m

omit [Interrupt] in
theorem markVars_size : ∀ (l : List Nat) (m : Array Bool), (markVars m l).size = m.size
  | [], _ => rfl
  | v :: l, m => by
    have ih := markVars_size l (m.setIfInBounds v true)
    simp only [markVars, List.foldl_cons, Array.size_setIfInBounds] at ih ⊢
    exact ih

omit [Interrupt] in
theorem markVars_getD : ∀ (l : List Nat) (m : Array Bool) (j : Nat), j < m.size →
    (markVars m l).getD j false = (m.getD j false || l.contains j)
  | [], m, j, _ => by simp [markVars]
  | v :: l, m, j, hj => by
    have ih := markVars_getD l (m.setIfInBounds v true) j (by rw [Array.size_setIfInBounds]; exact hj)
    simp only [markVars, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hv : v = j
    · subst hv
      simp [Array.getD_eq_getD_getElem?, hj]
    · have hjv : ¬ j = v := fun h => hv h.symm
      simp [Array.getD_eq_getD_getElem?, hv, hjv]

/-- The slots that occur in some binding of the variant, marked. -/
def substMarks (v : Variant y) : Array Bool :=
  v.subst.foldl (fun m d => markVars m d.vars) (Array.replicate v.sorts.size false)

omit [Interrupt] in
theorem marks_fold (j : Nat) : ∀ (L : List (D y)) (m : Array Bool), j < m.size →
    (L.foldl (fun m d => markVars m d.vars) m).getD j false = (m.getD j false || L.any fun d => d.vars.contains j)
  | [], m, _ => by simp
  | d :: L, m, hj => by
    rw [List.foldl_cons, marks_fold j L (markVars m d.vars) (by rw [markVars_size]; exact hj),
      markVars_getD _ _ _ hj, List.any_cons, Bool.or_assoc]

omit [Interrupt] in
theorem substMarks_getD (v : Variant y) (j : Nat) (hj : j < v.sorts.size) :
    (substMarks v).getD j false = v.subst.any fun d => d.vars.contains j := by
  rw [substMarks, ← Array.foldl_toList, marks_fold j _ _ (by simpa using hj), ← Array.any_toList]
  simp [Array.getD_eq_getD_getElem?, hj]

/-- `Variant.ok` with `allVarsD`, the slots of the bindings marked once
(`substMarks`) instead of listed for each slot of the term. -/
def Variant.okF (v : Variant y) : Bool :=
  let n := v.sorts.size
  (allVarsD (· < n) v.term && v.subst.all (allVarsD (· < n))) && wfD v.term && v.subst.all wfD &&
    let marks := substMarks v
    allVarsD (fun j => if j < n then marks.getD j false else v.subst.any fun d => d.vars.contains j) v.term

omit [Interrupt] in
theorem Variant.okF_eq (v : Variant y) : v.okF = v.ok := by
  have hp : (fun j => if j < v.sorts.size then (substMarks v).getD j false
      else v.subst.any fun d => d.vars.contains j) = fun j => v.subst.any fun d => d.vars.contains j := by
    funext j
    split
    · next hj => exact substMarks_getD v j hj
    · rfl
  simp only [Variant.okF, Variant.ok, Variant.below, allVarsD_eq, hp]

/-- `child` with `reducibleCF`, `rebuildNfF`, `normF` and `Variant.okF`. -/
def childF (th : Theory y) (fuel : Nat) (fr : Frame y) (u : Unifier y) : Option (Option (Variant y)) :=
  Interrupt.guard none fun _ =>
  let (eImgs, tImgs, sorts) := lift fr u.ne u.cs u.ans
  let vsN := fun j => sorts.getD j .msg
  let soN := fun j => sorts[j]?
  let θ := fun k => tImgs.getD (fr.tvIdx.getD k 0) (.var 0)
  let newSubst := fr.v.subst.map fun d => normF th.rt.vranks soN (subst θ d)
  if newSubst.any (reducibleCF th vsN) then some none else
  let repl := subst (fun j => eImgs.getD j (.var 0)) u.rhs
  let images : Array (Option Nat) := fr.tv.map fun k => match θ k with
    | .var i => if vsN i == fr.v.sortFn k then some i else none
    | _ => none
  let counts := images.foldl (fun acc o => match o with
    | some i => acc.modify i (· + 1)
    | none => acc) (Array.replicate sorts.size 0)
  let bad := fun k => match images.getD (fr.tvIdx.getD k 0) none with
    | some i => counts.getD i 0 != 1
    | none => true
  (rebuildNfF th vsN θ bad fuel fr.v.term u.path repl).bind fun t =>
    let w : Variant y := { subst := newSubst, term := t, sorts }
    if th.checked && !w.okF then none else some (some w)

theorem childF_eq (th : Theory y) (fuel : Nat) (fr : Frame y) (u : Unifier y) :
    childF th fuel fr u = child th fuel fr u := by
  have hr : ∀ vs, reducibleCF th vs = reducibleC th vs := fun vs => funext (reducibleCF_eq th vs)
  simp only [childF, child, normF_eq, hr, rebuildNfF_eq, Variant.okF_eq] <;> rfl

end

end TamarinAlgebra.MaudeVariants
