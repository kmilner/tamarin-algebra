import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariants
import TamarinAlgebra.Maude.Variants.MaudeVariantsFastNarrow
import TamarinAlgebra.Maude.Unify.MaudeUnifySparse

/-!
# The Maude-order variant generator, compiled faster

`TheoryMaudeVariants.runFast` is the contract export's reference code
`TheoryMaudeVariants.run` with some of the functions it calls replaced by
faster ones, each proved equal to the one it replaces; `runFast_eq` is the
equation `runFast = run` that the export's code uses. The definitions here
copy the reference's text and differ only in the calls they make, so each
equation is proved by rewriting with the equations below it.

The replacements:

* `narrowNameF`: the names of the unifier's slots without the number
  literals `2^40` and `2^41`, which the compiled code builds from their
  decimal digits on every call;
* `offerF`: the unifier filter (`offer`) with the eviction pass fused: a new
  unifier that no retained one subsumes keeps the retained unifiers it does
  not subsume, which are all of them when it subsumes none.
-/
namespace TamarinAlgebra.MaudeVariants
open TamarinAlgebra MaudeUnify

variable {y : Syms}

section
variable [Interrupt]

/-! ### Subsumption -/

/-- `Tuple.subsumesChecked`, the matcher's yes checked. -/
def Tuple.subsumesCheckedF (r : Ranks (Sig y)) (a b : Tuple y) : Bool :=
  a.subsumesCheckedFast r b

theorem Tuple.subsumesCheckedF_eq (r : Ranks (Sig y)) (a b : Tuple y) :
    a.subsumesCheckedF r b = a.subsumesChecked r b := Tuple.subsumesCheckedFast_eq r a b

/-- `subsumesV` with `Tuple.subsumesCheckedF`. -/
def subsumesVF (th : Theory y) (a b : Tuple y) : Bool :=
  if th.checked then a.subsumesCheckedF th.vr b else a.subsumes b

theorem subsumesVF_eq (th : Theory y) (a b : Tuple y) : subsumesVF th a b = subsumesV th a b := by
  simp only [subsumesVF, subsumesV, Tuple.subsumesCheckedF_eq]

/-- `Unifier.subsumes` with `Tuple.subsumesCheckedF`. -/
def Unifier.subsumesF (th : Theory y) (a b : Unifier y) : Bool :=
  if th.checked then a.tup.subsumesCheckedF th.vr b.tup else a.tup.subsumes b.tup

theorem Unifier.subsumesF_eq (th : Theory y) (a b : Unifier y) : a.subsumesF th b = a.subsumes th b := by
  simp only [Unifier.subsumesF, Unifier.subsumes, Tuple.subsumesCheckedF_eq]

/-! ### The folder -/

/-- `insertVariant` with `subsumesVF`. -/
def insertVariantF (th : Theory y) (folder : Array (Retained y)) (v : Variant y) (idx : Nat) (parent : Option Nat) :
    Option (Array (Retained y) × Array (Tuple y)) :=
  let tup := v.tuple
  if folder.any fun e => subsumesVF th e.tup tup then none else
  let anc := ancestors folder (folder.size + 1) parent
  let (_, kept, orphans) := folder.foldl (fun (evicted, kept, orphans) e =>
    Interrupt.guard (evicted, kept, orphans) fun _ =>
    if anc.contains e.idx then (evicted, kept.push e, orphans) else
    let parentGone := match e.parent with | some q => evicted.contains q | none => false
    if parentGone then
      (e.idx :: evicted, kept, if subsumesVF th tup e.tup then orphans else orphans.push e.tup)
    else if subsumesVF th tup e.tup then (e.idx :: evicted, kept, orphans) else (evicted, kept.push e, orphans))
    (([] : List Nat), (#[] : Array (Retained y)), (#[] : Array (Tuple y)))
  some (kept.push { idx, parent, v, tup }, orphans)

theorem insertVariantF_eq (th : Theory y) (folder : Array (Retained y)) (v : Variant y) (idx : Nat)
    (parent : Option Nat) : insertVariantF th folder v idx parent = insertVariant th folder v idx parent := by
  simp only [insertVariantF, insertVariant, subsumesVF_eq]
  rfl

/-- `offerKids` with `insertVariantF`. -/
def offerKidsF (th : Theory y) (i : Nat) (kids : List (Variant y)) (st : SearchSt y) : SearchSt y :=
  kids.foldl (fun st kv =>
    let idx := st.next
    let st := { st with next := idx + 1 }
    match insertVariantF th st.folder kv idx (some i) with
    | some (f, orphans) =>
      { st with folder := f, frontier := st.frontier.push idx,
                orphans := if orphans.isEmpty then st.orphans else st.orphans ++ orphans }
    | none => st) st

theorem offerKidsF_eq (th : Theory y) (i : Nat) (kids : List (Variant y)) (st : SearchSt y) :
    offerKidsF th i kids st = offerKids th i kids st := by
  simp only [offerKidsF, offerKids, insertVariantF_eq]
  rfl

/-! ### The unifier filter -/

/-- `offer` with `Unifier.subsumesF`, and one pass for the evictions. -/
def offerF (th : Theory y) (filter : Array (Unifier y)) (u : Unifier y) : Array (Unifier y) :=
  if filter.any (·.subsumesF th u) then filter
  else (filter.filter fun old => !u.subsumesF th old).push u

theorem offerF_eq (th : Theory y) (filter : Array (Unifier y)) (u : Unifier y) :
    offerF th filter u = offer th filter u := by
  unfold offerF offer
  simp only [Unifier.subsumesF_eq]
  cases h1 : (filter.any fun old => old.subsumes th u)
  · cases h2 : filter.any (u.subsumes th)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply Array.filter_eq_self.mpr
      intro old mem
      cases hc : u.subsumes th old
      · rfl
      · rw [Array.any_eq_true'.mpr ⟨old, mem, hc⟩] at h2
        cases h2
    · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

end

/-! ### The narrowing step -/

/-- `2^40`, built once. -/
@[noinline] def bit40 : Nat := 1 <<< 40

/-- `2^41`, built once. -/
@[noinline] def bit41 : Nat := 1 <<< 41

/-- `narrowName` with the constants `bit40` and `bit41`. -/
def narrowNameF (names : Array Nat) (ranks : Array Nat) (ne m : Nat) (j : Nat) : Nat :=
  if j < ne then names.getD j 0
  else if j < ne + m then bit40 + ranks.getD (j - ne) 0
  else bit41 + j

theorem narrowNameF_eq : @narrowNameF = @narrowName := rfl

section
variable [Interrupt]

/-- `unifyFree` with the sparse run `MaudeUnify.runS`. -/
def unifyFreeF (r : Ranks (Sig y)) (k : Nat) (sorts : List SortId)
    (eqs : List (D y × D y)) : Res (List (Answer (Sig y) × Array Nat)) :=
  match solveAll r k (MaudeUnify.start sorts) eqs with
  | .gaveUp => .gaveUp
  | .fail => .ok []
  | .ok st =>
    (MaudeUnify.runS r k st).bind (Res.concatMap fun st =>
      (finishFree r k sorts.length st).map fun a => a.toList)

theorem unifyFreeF_eq (r : Ranks (Sig y)) (k : Nat) (sorts : List SortId) (eqs : List (D y × D y)) :
    unifyFreeF r k sorts eqs = unifyFree r k sorts eqs := by
  simp only [unifyFreeF, unifyFree, MaudeUnify.runS_eq] <;> rfl

/-- `Tuple.embed` with the items read by index (`mapIdx`) and the least sorts
from the slots and their sorts without pairing them (`zipWith`). -/
def Tuple.embedF (em : Embedding) (ct : Tuple y) : Tuple y :=
  let n := ct.sorts.size
  let posOf := fun (j : Nat) => em.posOf.getD j 0
  { items := em.slots.mapIdx fun p j => match j with
      | some j => ct.items.getD j (.var 0)
      | none => .var (n + p),
    ms := Array.zipWith (fun j srt => match j with
      | some j => ct.ms.getD j .kind
      | none => MS.ofSort srt) em.slots em.sorts,
    keys := em.slots.map fun j => match j with
      | some j => ct.keys.getD j 0
      | none => 0,
    sorts := ct.sorts ++ em.sorts,
    msgOk := ct.msgOk && em.outOk,
    keyed := ct.keyed.map fun (j, k) => (posOf j, k),
    linMsg := ct.linMsg.map posOf ++ em.linMsg,
    linSorted := ct.linSorted.map (fun (j, s) => (posOf j, s)) ++ em.linSorted,
    vars := ct.vars.map fun (j, v) => (posOf j, v),
    rest := ct.rest.map posOf }

omit [Interrupt] in
theorem Tuple.embedF_eq (em : Embedding) (ct : Tuple y) : Tuple.embedF em ct = Tuple.embed em ct := by
  have hi : ∀ (n : Nat), (em.slots.mapIdx fun p j => match j with
      | some j => ct.items.getD j (.var 0)
      | none => (.var (n + p) : D y)) = em.slots.zipIdx.map fun (j, p) => match j with
      | some j => ct.items.getD j (.var 0)
      | none => .var (n + p) := by
    intro n
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_mapIdx, Array.getElem_map, Array.getElem_zipIdx, Nat.zero_add]
  have hm : Array.zipWith (fun j srt => match j with
      | some j => ct.ms.getD j .kind
      | none => MS.ofSort srt) em.slots em.sorts = (em.slots.zip em.sorts).map fun (j, srt) => match j with
      | some j => ct.ms.getD j .kind
      | none => MS.ofSort srt := by
    rw [Array.zip, Array.map_zipWith]
  unfold Tuple.embedF Tuple.embed
  simp only [hi, hm]
  rfl

/-- `canonical` with `narrowNameF`. -/
def canonicalF (th : Theory y) (fuel : Nat) (e : Eqn y) (node' : D y) (ranks : Array Nat)
    (csorts : Array SortId) (memo : Std.HashMap (RKey y) Bool) :
    Option (Array (CAnswer y) × Std.HashMap (RKey y) Bool) :=
  let ne := e.sorts.size
  let m := csorts.size
  let r1 : Ranks (Sig y) := th.rt.ranks (narrowNameF e.names ranks ne m)
  match unifyFreeF r1 fuel (e.sorts.toList ++ csorts.toList) [(e.lhs, node')] with
  | .gaveUp => none
  | .fail => some (#[], memo)
  | .ok answers =>
    some <| answers.foldl (fun (out, memo) (a, free) =>
      let outSorts := a.sorts.toArray
      let soN := fun j => outSorts[j]?
      let vsN := fun j => outSorts.getD j .msg
      let raw := a.images.toArray
      let mine := (raw.extract ne (ne + m)).map (normF th.rt.vranks soN)
      let (dropped, memo) := mine.foldl (fun (found, memo) d =>
        if found then (found, memo) else reducibleMemoF th vsN d memo) (false, memo)
      if dropped then
        (out.push { imgs := #[], sorts := #[], origin := #[], dropped, tup := Tuple.make #[] #[] }, memo)
      else
        let imgs := (raw.extract 0 ne).map (normF th.rt.vranks soN) ++ mine
        (out.push { imgs, sorts := outSorts, origin := free, dropped, tup := Tuple.make mine outSorts }, memo))
      ((#[] : Array (CAnswer y)), memo)

theorem canonicalF_eq (th : Theory y) (fuel : Nat) (e : Eqn y) (node' : D y) (ranks : Array Nat)
    (csorts : Array SortId) (memo : Std.HashMap (RKey y) Bool) :
    canonicalF th fuel e node' ranks csorts memo = canonical th fuel e node' ranks csorts memo := by
  have hn : ∀ r so, normF (y := y) r so = norm r so := fun r so => funext (normF_eq r so)
  simp only [canonicalF, canonical, narrowNameF_eq, reducibleMemoF_eq, hn, unifyFreeF_eq]
  rfl

/-- `offerAt` with `canonicalF`, `offerF` and `Tuple.embedF`. -/
def offerAtF (th : Theory y) (fuel : Nat) (site : Site y) (e : Eqn y) (st : Step y) : Option (Step y) :=
  let ne := e.sorts.size
  let key : CKey y := { eq := e.idx, node := site.node, ranks := site.ranks, sorts := site.csorts,
                        hash := site.hash }
  let found := match st.cache.answers.get? key with
    | some answers => some (answers, st.cache)
    | none =>
      (canonicalF th fuel e (rename (· + ne) site.node) site.ranks site.csorts st.cache.reducibles).map
        fun (answers, reducibles) => (answers, { answers := st.cache.answers.insert key answers, reducibles })
  found.map fun (answers, cache) =>
    let filter := answers.foldl (fun filter a =>
      Interrupt.guard filter fun _ =>
      if a.dropped then filter
      else offerF th filter
        { ans := a, cs := site.cs, ne, path := site.path, rhs := e.rhs, tup := Tuple.embedF site.em a.tup })
      st.filter
    { cache, filter }

theorem offerAtF_eq (th : Theory y) (fuel : Nat) (site : Site y) (e : Eqn y) (st : Step y) :
    offerAtF th fuel site e st = offerAt th fuel site e st := by
  simp only [offerAtF, offerAt, canonicalF_eq, offerF_eq, Tuple.embedF_eq]
  rfl

/-- `collect` with `offerAtF`. -/
def collectF (th : Theory y) (fuel : Nat) (fr : Frame y) : List (List Nat × D y) → Step y → Option (Step y)
  | [], st => some st
  | (path, node) :: rest, st =>
    let eqs := th.at (topKey node)
    if eqs.isEmpty then collectF th fuel fr rest st else
    let site := Site.of fr path.reverse node
    if th.checked && !site.covers node then none else
    let step := eqs.foldl (fun acc e => acc.bind fun st =>
      Interrupt.guard none fun _ => offerAtF th fuel site e st) (some st)
    step.bind (collectF th fuel fr rest)

theorem collectF_eq (th : Theory y) (fuel : Nat) (fr : Frame y) :
    ∀ (ps : List (List Nat × D y)) (st : Step y), collectF th fuel fr ps st = collect th fuel fr ps st
  | [], _ => rfl
  | (path, node) :: rest, st => by
    have ih : collectF th fuel fr rest = collect th fuel fr rest := funext (collectF_eq th fuel fr rest)
    simp only [collectF, collect, offerAtF_eq, ih]

/-- `narrow` with `collectF`. -/
def narrowF (th : Theory y) (fuel : Nat) (cache : UCache y) (v : Variant y) :
    Option (Array (Variant y) × UCache y) :=
  if th.checked && !v.below then none else do
  let fr := Frame.of v
  let st ← collectF th fuel fr (positions v.term).toList { filter := #[], cache }
  let out ← st.filter.foldlM (fun out u => (childF th fuel fr u).map fun c => match c with
    | some w => out.push w
    | none => out) #[]
  return (out, st.cache)

theorem narrowF_eq (th : Theory y) (fuel : Nat) (cache : UCache y) (v : Variant y) :
    narrowF th fuel cache v = narrow th fuel cache v := by
  simp only [narrowF, narrow, collectF_eq, childF_eq]
  rfl

/-! ### The search -/

/-- `expandLayer` with `narrowF` and `offerKidsF`. -/
def expandLayerF (th : Theory y) (fuel : Nat) (frontier : List Nat) (st : SearchSt y) : Option (SearchSt y) :=
  frontier.foldlM (fun st i =>
    Interrupt.guard none fun _ =>
    match st.folder.findIdx? (·.idx == i) with
    | none => some st
    | some p =>
      match st.folder[p]? with
      | none => some st
      | some r => (narrowF th fuel st.cache r.v).map fun (kids, cache) =>
        offerKidsF th i kids.toList
          { st with cache, folder := st.folder.modify p fun e => { e with expanded := true } }) st

theorem expandLayerF_eq (th : Theory y) (fuel : Nat) (frontier : List Nat) (st : SearchSt y) :
    expandLayerF th fuel frontier st = expandLayer th fuel frontier st := by
  simp only [expandLayerF, expandLayer, narrowF_eq, offerKidsF_eq]
  rfl

/-- `layersFrom` with `expandLayerF`. -/
def layersFromF (th : Theory y) (fuel : Nat) : Nat → Nat → SearchSt y → Array (Variant y) →
    Option (Array (Variant y) × SearchSt y)
  | 0, _, _, _ => none
  | n + 1, last, st, out =>
    if st.frontier.isEmpty then some (out, st) else
    Interrupt.guard none fun _ =>
    (expandLayerF th fuel st.frontier.toList { st with frontier := #[] }).bind fun st' =>
      let listed := st'.folder.filter (·.idx > last)
      if listed.isEmpty then some (out, st') else
      layersFromF th fuel n (listed.foldl (fun m r => max m r.idx) last)
        { st' with folder := st'.folder.map fun e => if e.idx > last then { e with listed := true } else e }
        (out ++ listed.map (·.v))

theorem layersFromF_eq (th : Theory y) (fuel : Nat) :
    ∀ (n last : Nat) (st : SearchSt y) (out : Array (Variant y)),
      layersFromF th fuel n last st out = layersFrom th fuel n last st out
  | 0, _, _, _ => rfl
  | n + 1, last, st, out => by
    have ih := layersFromF_eq th fuel n
    simp only [layersFromF, layersFrom, expandLayerF_eq, ih]

end

/-- `search` with `layersFromF`. -/
def searchF [Interrupt] (th : Theory y) (fuel layers : Nat) (qsorts : Array SortId) (qnames : Array Nat)
    (query : D y) : Option (Array (Variant y) × Array Nat × SearchSt y) := do
  let (r, order) ← root th fuel qsorts qnames query
  let st : SearchSt y :=
    { folder := #[{ idx := 0, parent := none, v := r, tup := r.tuple, listed := true }], frontier := #[0], next := 1,
      cache := {} }
  let (out, st) ← layersFromF th fuel layers 0 st #[r]
  return (out, order, st)

theorem searchF_eq [Interrupt] (th : Theory y) (fuel layers : Nat) (qsorts : Array SortId) (qnames : Array Nat)
    (query : D y) : searchF th fuel layers qsorts qnames query = search th fuel layers qsorts qnames query := by
  simp only [searchF, search, layersFromF_eq]

end TamarinAlgebra.MaudeVariants

namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting

section
variable {y : Syms}

/-- `emitD` reading the number of rows before it pushes the root's row, so
that the push does not copy the rows. -/
def emitDF (wrap : Nat) (vs : Array SortId) (off : Nat) :
    D y → Array (Array UInt64) → Option (Array (Array UInt64) × UInt64)
  | .var k, rows =>
    let n := rows.size
    some (rows.push #[0, (base + k).toUInt64, (codeOfSort (vs.getD k .msg)).toUInt64], (off + n).toUInt64)
  | .atom a, rows =>
    let n := rows.size
    some (rows.push #[1, (atomArg a).toUInt64, (a % 8).toUInt64], (off + n).toUInt64)
  | .free f args, rows => do
    guard (f < wrap)
    let (rows, cs) ← args.attach.foldlM (fun (rows, cs) ⟨d, _⟩ => do
      let (rows, c) ← emitDF wrap vs off d rows
      pure (rows, cs.push c)) (rows, (#[] : Array UInt64))
    let n := rows.size
    pure (rows.push (#[2, f.toUInt64] ++ cs), (off + n).toUInt64)
  | .comm f a b, rows => do
    let (rows, ca) ← emitDF wrap vs off a rows
    let (rows, cb) ← emitDF wrap vs off b rows
    let n := rows.size
    pure (rows.push #[3, f.toUInt64, ca, cb], (off + n).toUInt64)
  | .ac f args, rows => do
    let (rows, cs) ← args.attach.foldlM (fun (rows, cs) ⟨d, _⟩ => do
      let (rows, c) ← emitDF wrap vs off d rows
      pure (rows, cs.push c)) (rows, (#[] : Array UInt64))
    let n := rows.size
    pure (rows.push (#[4, f.toUInt64] ++ cs), (off + n).toUInt64)

theorem emitDF_eq (wrap : Nat) (vs : Array SortId) (off : Nat) :
    ∀ (d : D y) (rows : Array (Array UInt64)), emitDF wrap vs off d rows = emitD wrap vs off d rows
  | .var _, _ => by simp only [emitDF, emitD]
  | .atom _, _ => by simp only [emitDF, emitD]
  | .free f args, rows => by
    have ih : ∀ (d : {x // x ∈ args}) (rows : Array (Array UInt64)),
        emitDF wrap vs off d.val rows = emitD wrap vs off d.val rows := fun d rows => emitDF_eq wrap vs off d.val rows
    simp only [emitDF, emitD, ih]
  | .comm f a b, rows => by simp only [emitDF, emitD, emitDF_eq wrap vs off a, emitDF_eq wrap vs off b]
  | .ac f args, rows => by
    have ih : ∀ (d : {x // x ∈ args}) (rows : Array (Array UInt64)),
        emitDF wrap vs off d.val rows = emitD wrap vs off d.val rows := fun d rows => emitDF_eq wrap vs off d.val rows
    simp only [emitDF, emitD, ih]
termination_by d _ => sizeOf d
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem d.2; simp_all; omega)
    | (simp_all; omega)

/-- `encode` with `emitDF`. -/
def encodeF (wrap : Nat) (qsorts : Array SortId) (qnames : Array Nat) (order : Array Nat) (off : Nat)
    (out : Array (MaudeVariants.Variant y)) : Option (Array (Array UInt64) × Array (Array UInt64)) :=
  out.foldlM (fun (more, family) v => do
    let (more, row) ← v.subst.zipIdx.foldlM (fun (more, row) (d, j) => do
      let q := order.getD j 0
      let more := more.push #[0, (qnames.getD q 0).toUInt64, (codeOfSort (qsorts.getD q .msg)).toUInt64]
      let x := (off + more.size - 1).toUInt64
      let (more, b) ← emitDF wrap v.sorts off d more
      pure (more, row ++ #[x, b])) (more, (#[] : Array UInt64))
    pure (more, family.push row)) ((#[] : Array (Array UInt64)), (#[] : Array (Array UInt64)))

theorem encodeF_eq (wrap : Nat) (qsorts : Array SortId) (qnames : Array Nat) (order : Array Nat) (off : Nat)
    (out : Array (MaudeVariants.Variant y)) : encodeF wrap qsorts qnames order off out = encode wrap qsorts qnames order off out := by
  simp only [encodeF, encode, emitDF_eq]

end

section
variable [Interrupt]

/-- `fits` with `nfF` and `normF`. -/
def fitsF (lay : Layout) (th : Theory lay.syms) (fuel n : Nat) (qsorts : Array SortId) (order : Array Nat)
    (qroot : D lay.syms) (v : Variant lay.syms) : Bool :=
  let inV := fun j => decide (j < v.sorts.size)
  let sorted := fun (m : MS) (S : SortId) => match m with
    | .top | .kind => false
    | m => m.le (MS.ofSort S)
  wfD v.term && v.subst.all wfD && v.term.vars.all inV && v.subst.all (fun d => d.vars.all inV) &&
  v.term.vars.all (fun j => v.subst.any fun d => d.vars.contains j) &&
  v.subst.size == order.size &&
  v.subst.zipIdx.all (fun (d, j) => cleanD lay d && sorted (msortW v.sortFn d) (qsorts.getD (order.getD j 0) .msg)) &&
  (match components lay.wrap n v.term with
   | some cs => cs.all fun c => cleanD lay c && prodsOk th v.sortFn c
   | none => false) &&
  nfF th v.sortFn fuel (normF th.rt.vranks (fun j => v.sorts[j]?) (subst (fun j => v.subst.getD j (.var 0)) qroot)) ==
    some v.term

theorem fitsF_eq (lay : Layout) (th : Theory lay.syms) (fuel n : Nat) (qsorts : Array SortId) (order : Array Nat)
    (qroot : D lay.syms) (v : Variant lay.syms) :
    fitsF lay th fuel n qsorts order qroot v = fits lay th fuel n qsorts order qroot v := by
  simp only [fitsF, fits, nfF_eq, normF_eq] <;> rfl

section
variable {y : Syms}

/-- `coherent` with `Tuple.subsumesCheckedF`, each left side's tuple built once. -/
def coherentF (th : MaudeVariants.Theory y) : Bool :=
  let lts := th.eqs.map fun e' => Tuple.make #[e'.lhs] e'.sorts
  th.eqs.all fun e => match e.lhs with
    | .ac f ps =>
      let ext : D y := .ac f (ps ++ [.var e.sorts.size])
      let sorts := e.sorts.push (y.ac.getD f .msg).toSort
      let te := Tuple.make #[ext] sorts
      lts.any fun lt => lt.subsumesCheckedF th.vr te
    | _ => true

theorem coherentF_eq (th : MaudeVariants.Theory y) : coherentF th = coherent th := by
  simp only [coherentF, coherent, Array.any_map, Function.comp_def, Tuple.subsumesCheckedF_eq] <;> rfl

/-- `sameRules` with `Tuple.subsumesCheckedF`, each equation's tuple built once. -/
def sameRulesF (th : MaudeVariants.Theory y) (rules : List (Tuple y)) : Bool :=
  let ets := th.eqs.map fun e => Tuple.make #[e.lhs, e.rhs] e.sorts
  ets.all (fun te => rules.any fun r => r.subsumesCheckedF th.vr te) &&
  rules.all fun r => ets.any fun te => te.subsumesCheckedF th.vr r

theorem sameRulesF_eq (th : MaudeVariants.Theory y) (rules : List (Tuple y)) :
    sameRulesF th rules = sameRules th rules := by
  simp only [sameRulesF, sameRules, Array.all_map, Array.any_map, Function.comp_def, Tuple.subsumesCheckedF_eq]

end

/-- `answer` with `searchF` and `Tuple.subsumesCheckedF`. -/
def answerF (sig : Theory.Signature) (p : Theory.Packet) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (w : Array (Array UInt64)) (fuel : Nat) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Except UInt64 (Array (Array UInt64)) := do
  let lay := layout sig
  -- the module's equations, the query and the rules of the table, as dags
  let mod ← got (decodeRows lay module) otherReason
  let eqs ← got (sidePairs mod sides.toList) otherReason
  let ex ← got (decodeRows lay extra) otherReason
  let args ← got (roots.toList.mapM fun r => ex[r.toNat]?) otherReason
  let tn ← got (decodeRows lay p.ns) otherReason
  let rules ← got (sidePairs tn p.es.toList) otherReason
  let rt := rankTable lay w
  let eqns := eqs.toArray.zipIdx.map fun ((l, r), i) =>
    match numbered lay [l, r] with
    | ([l', r'], sorts, names) => mkEqn rt i sorts names l' r'
    | _ => mkEqn rt i #[] #[] l r
  let th : Theory lay.syms := { Theory.make rt eqns with checked := true }
  let ruleTuples := rules.map fun (l, r) =>
    let e := match numbered lay [l, r] with
      | ([l', r'], sorts, names) => mkEqn rt 0 sorts names l' r'
      | _ => mkEqn rt 0 #[] #[] l r
    Tuple.make #[e.lhs, e.rhs] e.sorts
  -- what the proof assumes of the module
  need (sortedB lay.syms && goodEqns th) otherReason
  need (coherentF th) notCoherent
  need (sameRulesF th ruleTuples) notSameRules
  -- no equation has a fact wrapper at the top of its left side
  need (th.eqs.all fun e => match topKey e.lhs with
    | some (0, f) => f < lay.wrap
    | _ => true) checkFailed
  need (args.all (prodsOk th fun i => (sortOfCode (i % 8)).getD .msg)) notCoherent
  let (q, qsorts, qnames) ← got (match numbered lay [wrapArgs lay args] with
    | ([q], qsorts, qnames) => some (q, qsorts, qnames)
    | _ => none) otherReason
  -- the search
  let (out, order, st) ← got (searchF th fuel fuel qsorts qnames q) searchGaveUp
  need (st.folder.all fun e => e.expanded && e.listed) checkFailed
  need (st.orphans.all fun o => st.folder.any fun e => e.tup.subsumesCheckedF th.vr o) checkFailed
  -- the reply, read back as the check reads it
  need (out.all fun v => v.sorts.size < idLimit) checkFailed
  let (more, family) ← got (encodeF lay.wrap qsorts qnames order extra.size out) checkFailed
  let whole := extra ++ more
  need (p.ns.size + whole.size < UInt64.size) checkFailed
  let ⟨_, rs, q', members⟩ ← got (SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size whole)
    (roots.map (Theory.place p.ns.size whole.size)) (family.map (·.map (Theory.place p.ns.size whole.size))))
    checkFailed
  let lifted := TableAmbient.liftRules rs
  need (CheckedReduction.rangeBound lifted && lifted.all fun r => CheckedVariants.nonvar r.lhs) checkFailed
  let keys := (q'.flatMap Term.variables).eraseDups
  need (members.all fun σ => VariantCertificate.normalOn lifted keys σ) checkFailed
  -- what the proof of the closure of the family asks of the listed variants; where a
  -- variant's term is not the normal form of its query instance (equations that are not
  -- confluent), the variant check decides
  let qroot := rootInput th qsorts qnames q order
  need (out.all (fun v => fitsF lay th fuel args.length qsorts order qroot v) ||
    VariantCertificate.check lifted q' members fuel 0 == .accepted) checkFailed
  return #[#[1, more.size.toUInt64]] ++ more ++ family

theorem answerF_eq (sig : Theory.Signature) (p : Theory.Packet) (extra : Array (Array UInt64))
    (roots : Array UInt64) (w : Array (Array UInt64)) (fuel : Nat) (module : Array (Array UInt64))
    (sides : Array UInt64) :
    answerF sig p extra roots w fuel module sides = answer sig p extra roots w fuel module sides := by
  simp only [answerF, answer, searchF_eq, Tuple.subsumesCheckedF_eq, fitsF_eq, encodeF_eq, coherentF_eq,
    sameRulesF_eq]
  rfl

/-- `run` with `answerF`. -/
def runFast (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64) (w : Array (Array UInt64))
    (fuel : UInt64) (module : Array (Array UInt64)) (sides : Array UInt64) : Array (Array UInt64) :=
  let p := Theory.wirePacket flags free ac nodes rules
  match SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
      (roots.map (Theory.place p.ns.size extra.size)) #[] with
  | none => #[#[0]]
  | some _ =>
    match Theory.Signature.ofWire flags free ac with
    | none => #[#[0]]
    | some sig =>
      match answerF sig p extra roots w fuel.toNat module sides with
      | .ok reply => reply
      | .error r => gaveUp r

end

theorem runFast_eq : @runFast = @run := by
  funext i flags free ac nodes rules extra roots w fuel module sides
  simp only [runFast, run, answerF_eq]
  rfl

/-- The compiled code of `run` is that of `runFast`. -/
@[csimp] theorem run_eq_runFast : @run = @runFast := runFast_eq.symm

end TamarinAlgebra.TheoryMaudeVariants
