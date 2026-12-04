import TamarinAlgebra.Variants.Check.CheckedVariantOverlap
import TamarinAlgebra.Rewrite.Tables.CheckedReduction
import TamarinAlgebra.Rewrite.Tables.TableDecrease

/-! A finite closed frontier certifies an individual variants reply directly on
the actual rule table. Each terminal row is replayed against all ordinary
reduction paths from its own input images. No global confluence or finite
variant property is needed when these local checks succeed. -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting MaudeOperations VariantJoin ReferenceVariantFrontier TupleNarrowingFrontier
variable {s : Signature} {n : Nat} {rs : List (Equation s)}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private def tracked (keys : List Variable) (p : Point s n) : Bool :=
  let vars := keys.flatMap fun v => (p.assignment.image v).variables
  (List.ofFn p.value).all fun t => t.variables.all vars.contains

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem tracks {keys : List Variable} {p : Point s n} (h : tracked keys p) :
    TableNarrowing.Tracked keys p := by
  intro i w occ
  have live := List.all_eq_true.mp (List.all_eq_true.mp h (p.value i) (List.mem_ofFn.mpr ⟨i,rfl⟩)) w
    ((Term.mem_variables ..).mpr occ)
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
  exact ⟨⟨v,hv⟩,(Term.mem_variables ..).mp hw⟩

private def reduce (rs : List (Equation s)) (fuel : Nat) (t : Term s) : Option (Term s) :=
  let depth := (TableDecrease.budget rs t).getD fuel
  if CheckedReduction.affordable rs depth 100000 t then CheckedReduction.run rs depth t else none

private theorem reduce_correct (bound : ReferenceReduction.Bound rs) (fuel : Nat) {t u}
    (ok : reduce rs fuel t = some u) : ReductionReply (ruleRoot rs) t u := by
  simp only [reduce] at ok
  split at ok
  · exact CheckedReduction.correct bound ok
  · contradiction

private def replay (rs : List (Equation s)) (fuel : Nat) (t v : Term s) : Bool :=
  match reduce rs fuel t with
  | some u => ReferenceMatching.equal u v
  | none => false

private theorem replay_correct (bound : ReferenceReduction.Bound rs) (fuel : Nat) (t v : Term s)
    (yes : replay rs fuel t v) : ReductionReply (ruleRoot rs) t v := by
  unfold replay at yes
  split at yes
  next u ran =>
    have reply := reduce_correct bound fuel ran
    have eq := (ReferenceMatching.equal_iff ..).mp yes
    refine ⟨⟨reply.normalForm.1.trans (.basis eq),(normal_equiv _ eq).mp reply.normalForm.2.1,
      fun k kt => Term.checkSort_sound _ _
        ((SortClash.check_equiv eq k) ▸ Term.checkSort_complete (reply.normalForm.2.2 k kt))⟩,
      fun w hw => (reply.unique w hw).trans eq⟩
  next => contradiction

private def replays (rs : List (Equation s)) (fuel : Nat) (query : Fin n → Term s) (p : Point s n) :=
  (List.finRange n).all fun i => replay rs fuel (p.assignment.apply (query i)) (p.value i)

private theorem row_correct (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (fuel : Nat) (query : Fin n → Term s)
    (p : Point s n) (term : terminal rs (keysOf query) p) (ok : replays rs fuel query p) :
    let a := p.answer (keysOf query)
    a.Sound (ruleRoot rs) (List.ofFn query) ∧ a.Safe (List.ofFn query) [] ∧
      a.Reconstructible (ruleRoot rs) (List.ofFn query) := by
  let keys := keysOf query
  let a := p.answer keys
  have same (i : Fin n) : a.subst.apply (query i) = p.assignment.apply (query i) := by
    apply Term.subst_eq_of_agree
    intro v hv
    exact (p.row keys).project_key (fun j => p.assignment.sorted j.val)
      ⟨v,(observed query v).mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hv⟩⟩
  have per (i : Fin n) : ReductionReply (ruleRoot rs) (a.subst.apply (query i)) (p.value i) := by
    rw [same]
    exact replay_correct bound fuel _ _ (List.all_eq_true.mp ok i (List.mem_finRange _))
  have sound : a.Sound (ruleRoot rs) (List.ofFn query) :=
    ⟨(p.row keys).project_normal (fun j => p.assignment.sorted j.val) vars ((terminal_iff bound keys p).mp term),
     alignedFn query p.value (fun i => (per i).normalForm)⟩
  refine ⟨sound,⟨fun v hv => a.subst.outside v (fun h => hv ((observed query v).mp h)),
    by simp,by simp⟩,Variant.reconstructible_of_unique sound ?_⟩
  rintro t ht u v hu hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ((per i).unique u hu).trans ((per i).unique v hv).symm

private def next (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (keys : List Variable) (p : Point s n) : List (Point s n) :=
  let u := MixedUnification.verified (s := s)
  expand p (TableNarrowing.atPoint u bound (TableNarrowing.groups u bound vars) keys p).branches

private theorem successors (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (keys : List Variable) (p : Point s n)
    (hp : tracked keys p) : Successors rs (p.row keys) ((next bound vars keys p).map (Point.row · keys)) := by
  let u := MixedUnification.verified (s := s)
  exact expand_covers keys p _ ((TableNarrowing.atPoint u bound (TableNarrowing.groups u bound vars)
    keys p).covers (tracks hp))

def certify (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (query : Fin n → Term s) (fuel : Nat) (states : List (Point s n)) (seeded : seed query ∈ states) :
    Option {answers // Reply (ruleRoot rs) (List.ofFn query) answers} := by
  let keys := keysOf query
  let kept := states.filter (terminal rs keys)
  let rows := kept.map (Point.answer · keys)
  if !states.all (fun p => FrontierWork.admits rs ((keys.map p.assignment.image) ++ List.ofFn p.value) (fuel+1)) then
    exact none
  else if tracks : states.all (tracked keys) then
    if closed : accounted rs keys states (next bound vars keys) then
      if nonempty : !rows.isEmpty then
        if replayed : kept.all (replays rs fuel query) then
          have row (p) (hp : p ∈ kept) := row_correct bound vars fuel query p
            (List.mem_filter.mp hp).2 (List.all_eq_true.mp replayed p hp)
          if agree : compatible rs fuel keys kept then
            have family : CompleteVariants (ruleRoot rs) (List.ofFn query) rows :=
              ⟨fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).1,
               covered bound vars query states seeded _ (fun p hp => successors bound vars keys p
                 (List.all_eq_true.mp tracks p hp)) closed⟩
            exact some ⟨rows,⟨⟨family,by simpa using nonempty,
              fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).2.1,
              fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).2.2⟩,
              unique_of_checked bound vars query fuel kept family agree⟩⟩
          else exact none
        else exact none
      else exact none
    else exact none
  else exact none

/-- Charge every expanded tuple coordinate against every rule, including
a second expansion when validating closure. This bounds the number and size
of positional requests independently of how many breadth-first layers fit. -/
private def charge (tableSize : Nat) (states : List (Point s n)) (keys : List Variable) : Nat :=
  (states.map fun p =>
    let images := (keys.map fun v => FiniteOccurs.nodes (p.assignment.image v)).sum
    let values := ((List.ofFn p.value).map FiniteOccurs.nodes).sum
    (1 + tableSize) * (1 + values + images)).sum

private def search (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (query : Fin n → Term s) (fuel tableSize credits : Nat) (states frontier : List (Point s n))
    (seeded : seed query ∈ states) :
    Nat → Option {answers // Reply (ruleRoot rs) (List.ofFn query) answers}
  | 0 =>
    if charge tableSize states (keysOf query) ≤ credits then certify bound vars query fuel states seeded
    else none
  | depth+1 =>
    let keys := keysOf query
    let cost := charge tableSize frontier keys
    if cost > credits || !frontier.all (fun p =>
      FrontierWork.admits rs ((keys.map p.assignment.image) ++ List.ofFn p.value) (fuel+1)) then none else
    let expanded := frontier.flatMap (next bound vars keys)
    let remaining := credits - cost
    if expanded.length > remaining then none else
    -- A successor with a reducible input image needs no member: `accounted`
    -- passes it, so it is not kept and not expanded.
    let children := expanded.filter fun p => keys.all fun v => normal rs (p.assignment.image v)
    let subsumes := fun (a b : Point s n) =>
      ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (a.row keys) (b.row keys)
    -- Fold the new layer before expanding it. Closure is certified against
    -- every unpruned successor, including redundant sort refinements.
    let fresh := children.foldl (init := []) fun kept child =>
      if states.any (subsumes · child) || kept.any (subsumes · child) then kept
      else child :: kept.filter (fun p => !subsumes child p)
    let remaining := remaining - expanded.length
    if fresh.isEmpty then
      if charge tableSize states keys ≤ remaining then certify bound vars query fuel states seeded
      else none
    else search bound vars query fuel tableSize remaining (fresh ++ states) fresh (List.mem_append_right _ seeded) depth

def nonvar (t : Term s) := match t with
  | .var _ => false
  | _ => true

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem varsNormal (rs : List (Equation s)) (h : rs.all (fun r => nonvar r.lhs)) :
    Normalized (ruleRoot rs) Substitution.identity := by
  intro v rhs ⟨l,r,pre,fire,_⟩
  change EquivB (.var v) l at pre
  cases l <;> cases pre.head_eq
  cases fire with
  | root hroot =>
    obtain ⟨e,he,σ,same,_⟩ := hroot
    have good := List.all_eq_true.mp h e he
    cases hl : e.lhs <;> simp [nonvar,hl,Substitution.apply,Term.subst] at good same

/-- Return a certified family or decline the whole query. The bounds control
the search for a certificate and the local reduction check, respectively. -/
def solve (rules : List (Equation s)) (query : List (Term s)) (depth fuel : Nat) :
    Option {answers // Reply (ruleRoot rules) query answers} :=
  if hb : CheckedReduction.rangeBound rules then
    if hv : rules.all (fun r => nonvar r.lhs) then
      -- A successful reconstruction needs an unambiguous replay. Check
      -- the input tuple before invoking potentially branching narrowing.
      if !query.all (fun t => (reduce rules fuel t).isSome) then none else
      let tableSize := (rules.map fun r => FiniteOccurs.nodes r.lhs + FiniteOccurs.nodes r.rhs).sum
      let out := search ((CheckedReduction.rangeBound_iff rules).mp hb) (varsNormal rules hv)
        (fun i : Fin query.length => query[i]) fuel tableSize (256 * (fuel + 1)) [seed (fun i : Fin query.length => query[i])]
        [seed (fun i : Fin query.length => query[i])] List.mem_cons_self depth
      out.map fun a => ⟨a.val,by simpa using a.property⟩
    else none
  else none

end TamarinAlgebra.CheckedVariants

/-! ## Failures of `solve` that no budget changes

Diagnostics only: nothing the certifier runs reads these definitions.
`solveRefuted` names a failure of `solve` that does not come from one of its
limits, and `solve_of_refuted` says `solve` then fails at every budget and every
depth.

The limits of `solve` at a budget `fuel` are: the depth of the reductions
(`reduce`, `TableDecrease.budget` or else `fuel`), the work allowance of
`FrontierWork.admits` (`fuel + 1`), the credits of `search` (`256 * (fuel + 1)`),
the number of layers of `search` (its depth), and the bounds of `compatible`.
What `search` expands does not depend on any of them: two runs at different
budgets build the same layers until one of them stops at a limit. A run that
stops at its depth certifies the states it has, which succeeds only when they
are closed (`accounted`), and then the next layer is empty: so a run that went
on past that layer at another budget had no such success to miss. The work
allowance of `CheckedReduction.affordable` in `reduce` is fixed (`100000`), and
so is the depth `TableDecrease.budget` gives: a failure under them is the same
at every budget. -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting MaudeOperations VariantJoin ReferenceVariantFrontier TupleNarrowingFrontier
variable {s : Signature} {n : Nat} {rs : List (Equation s)}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private def reduceRefuted (rs : List (Equation s)) (fuel : Nat) (t : Term s) : Bool :=
  let depth := (TableDecrease.budget rs t).getD fuel
  ((TableDecrease.budget rs t).isSome && (reduce rs fuel t).isNone) ||
    CheckedReduction.affordableRefuted rs depth 100000 t || CheckedReduction.runRefuted rs depth t

private theorem reduce_of_refuted {fuel : Nat} {t : Term s} (h : reduceRefuted rs fuel t) (fuel' : Nat) :
    reduce rs fuel' t = none := by
  unfold reduceRefuted at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨fixed, none_⟩ | aff) | run
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp fixed
    have same (f : Nat) : reduce rs f t = reduce rs fuel t := by
      simp only [reduce, hd, Option.getD_some]
    rw [same]
    simpa using none_
  · unfold reduce
    dsimp only
    cases hd : TableDecrease.budget rs t with
    | some d =>
      simp only [hd, Option.getD_some] at aff
      simp [CheckedReduction.affordable_of_refuted aff]
    | none =>
      simp only [hd, Option.getD_none] at aff
      simp [CheckedReduction.affordable_of_refuted aff]
  · unfold reduce
    dsimp only
    split
    · cases hd : TableDecrease.budget rs t with
      | some d =>
        simp only [hd, Option.getD_some] at run ⊢
        exact CheckedReduction.run_of_refuted run _
      | none =>
        simp only [hd, Option.getD_none] at run ⊢
        exact CheckedReduction.run_of_refuted run _
    · rfl

private theorem reduce_det {fuel : Nat} {t u : Term s} (h : reduce rs fuel t = some u) (fuel' : Nat) :
    reduce rs fuel' t = some u ∨ reduce rs fuel' t = none := by
  unfold reduce at h ⊢
  dsimp only at h ⊢
  split at h
  · split
    · exact CheckedReduction.run_det h _
    · exact .inr rfl
  · cases h

private def replayRefuted (rs : List (Equation s)) (fuel : Nat) (t v : Term s) : Bool :=
  match reduce rs fuel t with
  | some u => !ReferenceMatching.equal u v
  | none => reduceRefuted rs fuel t

private theorem replay_of_refuted {fuel : Nat} {t v : Term s} (h : replayRefuted rs fuel t v) (fuel' : Nat) :
    replay rs fuel' t v = false := by
  unfold replayRefuted at h
  unfold replay
  split at h
  · rename_i u hu
    rcases reduce_det hu fuel' with same | out
    · simpa [same] using h
    · simp [out]
  · simp [reduce_of_refuted h fuel']

private def replaysRefuted (rs : List (Equation s)) (fuel : Nat) (query : Fin n → Term s) (p : Point s n) : Bool :=
  (List.finRange n).any fun i => replayRefuted rs fuel (p.assignment.apply (query i)) (p.value i)

private theorem replays_of_refuted {fuel : Nat} {query : Fin n → Term s} {p : Point s n}
    (h : replaysRefuted rs fuel query p) (fuel' : Nat) : replays rs fuel' query p = false := by
  unfold replaysRefuted at h
  unfold replays
  obtain ⟨i, mem, hi⟩ := List.any_eq_true.mp h
  exact List.all_eq_false.mpr ⟨i, mem, by simp [replay_of_refuted hi fuel']⟩

/-- The work allowance a state needs, as `certify` and `search` check it. -/
private def admitted (rs : List (Equation s)) (fuel : Nat) (keys : List Variable) (states : List (Point s n)) :
    Bool :=
  states.all fun p => FrontierWork.admits rs ((keys.map p.assignment.image) ++ List.ofFn p.value) (fuel+1)

private theorem certify_some {bound : ReferenceReduction.Bound rs}
    {vars : Normalized (ruleRoot rs) Substitution.identity} {query : Fin n → Term s} {fuel : Nat}
    {states : List (Point s n)} {seeded : seed query ∈ states} {a}
    (h : certify bound vars query fuel states seeded = some a) :
    states.all (tracked (keysOf query)) = true ∧
    accounted rs (keysOf query) states (next bound vars (keysOf query)) = true ∧
    (states.filter (terminal rs (keysOf query))).isEmpty = false ∧
    (states.filter (terminal rs (keysOf query))).all (replays rs fuel query) = true ∧
    compatible rs fuel (keysOf query) (states.filter (terminal rs (keysOf query))) = true := by
  unfold certify at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i tracks
    split at h
    · rename_i closed
      split at h
      · rename_i nonempty
        split at h
        · rename_i replayed
          split at h
          · rename_i agree
            exact ⟨tracks, closed, by simpa using nonempty, replayed, agree⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- `certify` fails at every budget: the states are not tracked or not closed,
no state is terminal, a terminal state does not replay, or two terminal states
disagree, in a way no budget changes. -/
private def certifyRefuted (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (query : Fin n → Term s) (fuel : Nat)
    (states : List (Point s n)) : Bool :=
  let keys := keysOf query
  let kept := states.filter (terminal rs keys)
  if !admitted rs fuel keys states then false
  else if !states.all (tracked keys) then true
  else if !accounted rs keys states (next bound vars keys) then true
  else if kept.isEmpty then true
  else if !kept.all (replays rs fuel query) then kept.any (replaysRefuted rs fuel query)
  else compatibleRefuted rs keys kept

private theorem certify_of_refuted {bound : ReferenceReduction.Bound rs}
    {vars : Normalized (ruleRoot rs) Substitution.identity} {query : Fin n → Term s} {fuel : Nat}
    {states : List (Point s n)} (h : certifyRefuted bound vars query fuel states) (fuel' : Nat)
    (seeded : seed query ∈ states) : certify bound vars query fuel' states seeded = none := by
  cases hc : certify bound vars query fuel' states seeded with
  | none => rfl
  | some a =>
    exfalso
    obtain ⟨tracks, closed, nonempty, replayed, agree⟩ := certify_some hc
    unfold certifyRefuted at h
    dsimp only at h
    simp only [tracks, closed, nonempty, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    split at h
    · obtain ⟨p, mem, hp⟩ := List.any_eq_true.mp h
      have := List.all_eq_true.mp replayed p mem
      rw [replays_of_refuted hp fuel'] at this
      cases this
    · rw [compatible_of_refuted h fuel'] at agree
      cases agree

/-- The successors of the frontier that `search` keeps, folded against the states. -/
private def fresh (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (keys : List Variable) (states frontier : List (Point s n)) : List (Point s n) :=
  let expanded := frontier.flatMap (next bound vars keys)
  let children := expanded.filter fun p => keys.all fun v => normal rs (p.assignment.image v)
  let subsumes := fun (a b : Point s n) =>
    ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (a.row keys) (b.row keys)
  children.foldl (init := []) fun kept child =>
    if states.any (subsumes · child) || kept.any (subsumes · child) then kept
    else child :: kept.filter (fun p => !subsumes child p)

private theorem search_succ {bound : ReferenceReduction.Bound rs}
    {vars : Normalized (ruleRoot rs) Substitution.identity} {query : Fin n → Term s}
    {fuel tableSize credits : Nat} {states frontier : List (Point s n)} {seeded : seed query ∈ states}
    {depth : Nat} :
    search bound vars query fuel tableSize credits states frontier seeded (depth+1) =
      let keys := keysOf query
      let cost := charge tableSize frontier keys
      if cost > credits || !admitted rs fuel keys frontier then none else
      let expanded := frontier.flatMap (next bound vars keys)
      if expanded.length > credits - cost then none else
      let F := fresh bound vars keys states frontier
      if F.isEmpty then
        if charge tableSize states keys ≤ credits - cost - expanded.length then
          certify bound vars query fuel states seeded
        else none
      else search bound vars query fuel tableSize (credits - cost - expanded.length) (F ++ states) F
        (List.mem_append_right _ seeded) depth := rfl

/-- A closed set of states leaves no successor of its frontier to keep. -/
private theorem fresh_nil {bound : ReferenceReduction.Bound rs}
    {vars : Normalized (ruleRoot rs) Substitution.identity} {keys : List Variable}
    {states frontier : List (Point s n)} (closed : accounted rs keys states (next bound vars keys))
    (sub : ∀ p ∈ frontier, p ∈ states) : fresh bound vars keys states frontier = [] := by
  unfold fresh
  dsimp only
  generalize hstep : (fun (kept : List (Point s n)) (child : Point s n) =>
    if (states.any fun q => ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (q.row keys) (child.row keys)) ||
      kept.any (fun q => ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (q.row keys) (child.row keys))
    then kept
    else child :: kept.filter (fun p =>
      !ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (child.row keys) (p.row keys))) = step
  have covered : ∀ c ∈ (frontier.flatMap (next bound vars keys)).filter
      (fun p => keys.all fun v => normal rs (p.assignment.image v)),
      (states.any fun q => ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (q.row keys) (c.row keys)) = true := by
    intro c hc
    obtain ⟨hc, normalInputs⟩ := List.mem_filter.mp hc
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp hc
    have := List.all_eq_true.mp (List.all_eq_true.mp closed p (sub p hp)) c hcp
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with notNormal | found
    · have nn : (keys.all fun v => normal rs (c.assignment.image v)) = false := notNormal
      rw [nn] at normalInputs
      cases normalInputs
    · exact found
  generalize (frontier.flatMap (next bound vars keys)).filter
      (fun p => keys.all fun v => normal rs (p.assignment.image v)) = children at covered
  induction children with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons]
    have keep : step [] c = [] := by
      subst hstep
      simp [covered c List.mem_cons_self]
    rw [keep]
    exact ih fun c' hc' => covered c' (List.mem_cons_of_mem _ hc')

/-- `search` fails at every budget and depth: it reaches, within the limits of
`fuel` and `credits`, a closed layer whose states `certify` refutes. Stopping
at a limit, or at its own depth before the states are closed, is not refuted. -/
private def searchRefuted (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (query : Fin n → Term s)
    (fuel tableSize credits : Nat) (states frontier : List (Point s n)) : Nat → Bool
  | 0 =>
    charge tableSize states (keysOf query) ≤ credits &&
      accounted rs (keysOf query) states (next bound vars (keysOf query)) &&
      certifyRefuted bound vars query fuel states
  | depth+1 =>
    let keys := keysOf query
    let cost := charge tableSize frontier keys
    if cost > credits || !admitted rs fuel keys frontier then false else
    let expanded := frontier.flatMap (next bound vars keys)
    if expanded.length > credits - cost then false else
    let F := fresh bound vars keys states frontier
    if F.isEmpty then
      charge tableSize states keys ≤ credits - cost - expanded.length &&
        certifyRefuted bound vars query fuel states
    else searchRefuted bound vars query fuel tableSize (credits - cost - expanded.length) (F ++ states) F depth

private theorem search_of_refuted {bound : ReferenceReduction.Bound rs}
    {vars : Normalized (ruleRoot rs) Substitution.identity} {query : Fin n → Term s} {tableSize : Nat} :
    ∀ (depth fuel credits : Nat) (states frontier : List (Point s n)),
      searchRefuted bound vars query fuel tableSize credits states frontier depth →
      (∀ p ∈ frontier, p ∈ states) →
      ∀ (fuel' credits' depth' : Nat) (seeded : seed query ∈ states),
        search bound vars query fuel' tableSize credits' states frontier seeded depth' = none := by
  intro depth
  induction depth with
  | zero =>
    intro fuel credits states frontier h sub fuel' credits' depth' seeded
    simp only [searchRefuted, Bool.and_eq_true] at h
    obtain ⟨⟨_, closed⟩, refuted⟩ := h
    have none_ := certify_of_refuted refuted fuel' seeded
    cases depth' with
    | zero =>
      simp only [search]
      split
      · exact none_
      · rfl
    | succ depth' =>
      rw [search_succ]
      dsimp only
      split
      · rfl
      split
      · rfl
      rw [fresh_nil closed sub]
      simp only [List.isEmpty_nil, ↓reduceIte]
      split
      · exact none_
      · rfl
  | succ depth ih =>
    intro fuel credits states frontier h sub fuel' credits' depth' seeded
    simp only [searchRefuted] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i empty
      have none_ := certify_of_refuted (Bool.and_eq_true_iff.mp h).2 fuel' seeded
      cases depth' with
      | zero =>
        simp only [search]
        split
        · exact none_
        · rfl
      | succ depth' =>
        rw [search_succ]
        dsimp only
        split
        · rfl
        split
        · rfl
        try rw [ite_cond_eq_true _ _ (eq_true empty)]
        split
        · exact none_
        · rfl
    · rename_i nonempty
      have open_ : certify bound vars query fuel' states seeded = none := by
        cases hc : certify bound vars query fuel' states seeded with
        | none => rfl
        | some a =>
          obtain ⟨_, closed, _⟩ := certify_some hc
          rw [fresh_nil closed sub] at nonempty
          simp at nonempty
      cases depth' with
      | zero =>
        simp only [search]
        split
        · exact open_
        · rfl
      | succ depth' =>
        rw [search_succ]
        dsimp only
        split
        · rfl
        split
        · rfl
        try rw [ite_cond_eq_false _ _ (eq_false nonempty)]
        exact ih _ _ _ _ h (fun p hp => List.mem_append_left _ hp) fuel' _ depth' _

/-- `solve rules query depth fuel` fails at every `depth` and `fuel`: the rules
are not range restricted or have a variable left side, a term of the query has
no unique normal form within the fixed limits of `reduce`, or the search
reaches, within its limits at `fuel` and depth `fuel`, a closed layer that
`certify` refutes. A failure at a limit is not refuted. -/
def solveRefuted (rules : List (Equation s)) (query : List (Term s)) (fuel : Nat) : Bool :=
  if hb : CheckedReduction.rangeBound rules then
    if hv : rules.all (fun r => nonvar r.lhs) then
      if !query.all (fun t => (reduce rules fuel t).isSome) then query.any (reduceRefuted rules fuel)
      else
        let tableSize := (rules.map fun r => FiniteOccurs.nodes r.lhs + FiniteOccurs.nodes r.rhs).sum
        searchRefuted ((CheckedReduction.rangeBound_iff rules).mp hb) (varsNormal rules hv)
          (fun i : Fin query.length => query[i]) fuel tableSize (256 * (fuel + 1))
          [seed (fun i : Fin query.length => query[i])] [seed (fun i : Fin query.length => query[i])] fuel
    else true
  else true

theorem solve_of_refuted {rules : List (Equation s)} {query : List (Term s)} {fuel : Nat}
    (h : solveRefuted rules query fuel) (depth' fuel' : Nat) : solve rules query depth' fuel' = none := by
  unfold solveRefuted at h
  unfold solve
  split
  · rename_i hb
    simp only [hb, ↓reduceDIte] at h
    split
    · rename_i hv
      simp only [hv, ↓reduceDIte] at h
      split
      · rfl
      · rename_i reduced
        split at h
        · obtain ⟨t, mem, ht⟩ := List.any_eq_true.mp h
          simp only [Bool.not_eq_true', List.all_eq_false,
            not_exists, not_and] at reduced
          exact absurd (reduce_of_refuted ht fuel') (by simpa using reduced t mem)
        · dsimp only at h ⊢
          rw [search_of_refuted _ _ _ _ _ h (fun p hp => hp) fuel' _ depth' _]
          rfl
    · rfl
  · rfl

end TamarinAlgebra.CheckedVariants
