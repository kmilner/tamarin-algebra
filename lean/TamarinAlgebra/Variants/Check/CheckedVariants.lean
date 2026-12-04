import TamarinAlgebra.Variants.Check.CheckedVariantOverlap
import TamarinAlgebra.Rewrite.Tables.CheckedReduction
import TamarinAlgebra.Rewrite.SymbolWeight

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

private theorem replay_correct {t u v : Term s} (reply : ReductionReply (ruleRoot rs) t u)
    (yes : ReferenceMatching.equal u v) : ReductionReply (ruleRoot rs) t v := by
  have eq := (ReferenceMatching.equal_iff ..).mp yes
  exact ⟨⟨reply.normalForm.1.trans (.basis eq),(normal_equiv _ eq).mp reply.normalForm.2.1,
    fun k kt => Term.checkSort_sound _ _
      ((SortClash.check_equiv eq k) ▸ Term.checkSort_complete (reply.normalForm.2.2 k kt))⟩,
    fun w hw => (reply.unique w hw).trans eq⟩

/-- Whether `t` reduces to `v` (`CheckedReduction.run` at `SymbolWeight.depth w t`),
charging the work of the reduction. -/
private def replay (bound : ReferenceReduction.Bound rs) (w : Head s → Nat) (t v : Term s) :
    Work {ok : Bool // ok → ReductionReply (ruleRoot rs) t v} := do
  let ⟨o,ran⟩ ← CheckedReduction.runWork rs (SymbolWeight.depth w t) t
  match o, ran with
  | some u, ran =>
    if yes : ReferenceMatching.equal u v then
      pure ⟨true,fun _ => replay_correct (CheckedReduction.correct bound ran.symm) yes⟩
    else pure ⟨false,nofun⟩
  | none, _ => pure ⟨false,nofun⟩

/-- Each value of the point is the normal form of its query term. -/
private def replays (bound : ReferenceReduction.Bound rs) (w : Head s → Nat) (query : Fin n → Term s)
    (p : Point s n) : Work {ok : Bool // ok → ∀ i ∈ List.finRange n,
      ReductionReply (ruleRoot rs) (p.assignment.apply (query i)) (p.value i)} :=
  Work.allP (List.finRange n) fun i => replay bound w (p.assignment.apply (query i)) (p.value i)

private theorem row_correct (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (query : Fin n → Term s)
    (p : Point s n) (term : terminal rs (keysOf query) p)
    (ok : ∀ i ∈ List.finRange n, ReductionReply (ruleRoot rs) (p.assignment.apply (query i)) (p.value i)) :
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
    exact ok i (List.mem_finRange _)
  have sound : a.Sound (ruleRoot rs) (List.ofFn query) :=
    ⟨(p.row keys).project_normal (fun j => p.assignment.sorted j.val) vars ((terminal_iff bound keys p).mp term),
     alignedFn query p.value (fun i => (per i).normalForm)⟩
  refine ⟨sound,⟨fun v hv => a.subst.outside v (fun h => hv ((observed query v).mp h)),
    by simp,by simp⟩,Variant.reconstructible_of_unique sound ?_⟩
  rintro t ht u v hu hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact ((per i).unique u hu).trans ((per i).unique v hv).symm

/-- The image of `v` under `σ`, read from a table of images when `v` has an
entry. -/
private def cached (σ : Substitution s) : List (Variable × Term s) → Variable → Term s
  | [], v => σ.image v
  | (w,t) :: rest, v => if v = w then t else cached σ rest v

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem cached_eq (σ : Substitution s) (keys : List Variable) (v : Variable) :
    cached σ (keys.map fun w => (w,σ.image w)) v = σ.image v := by
  induction keys with
  | nil => rfl
  | cons w keys ih =>
    simp only [List.map_cons, cached]
    split
    · rename_i same; rw [same]
    · exact ih

/-- The point `p` with its values and the images of the keys computed once.
A point's substitution and values are functions composed along the narrowing
steps that led to it; this keeps the next step from recomputing the chain. -/
private def materialize (keys : List Variable) (p : Point s n) : Point s n :=
  let σ := p.assignment
  let table := keys.map fun w => (w,σ.image w)
  let values := Array.ofFn p.value
  ⟨{ image := cached σ table, support := σ.support,
     outside := fun v h => (cached_eq σ keys v).trans (σ.outside v h),
     sorted := fun v => (cached_eq σ keys v) ▸ σ.sorted v },
   fun i => values[i.val]'(by simp [values])⟩

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem materialize_eq (keys : List Variable) (p : Point s n) : materialize keys p = p := by
  obtain ⟨⟨image,support,outside,sorted⟩,value⟩ := p
  have images : cached ⟨image,support,outside,sorted⟩ (keys.map fun w => (w,image w)) = image :=
    funext fun v => cached_eq ⟨image,support,outside,sorted⟩ keys v
  simp only [materialize, images, Array.getElem_ofFn]

private def next (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (keys : List Variable) (p : Point s n) : List (Point s n) :=
  let u := MixedUnification.verified (s := s)
  (expand p (TableNarrowing.atPoint u bound (TableNarrowing.groups u bound vars) keys p).branches).map
    (materialize keys)

private theorem successors (bound : ReferenceReduction.Bound rs)
    (vars : Normalized (ruleRoot rs) Substitution.identity) (keys : List Variable) (p : Point s n)
    (hp : tracked keys p) : Successors rs (p.row keys) ((next bound vars keys p).map (Point.row · keys)) := by
  let u := MixedUnification.verified (s := s)
  have same : (next bound vars keys p) =
      expand p (TableNarrowing.atPoint u bound (TableNarrowing.groups u bound vars) keys p).branches := by
    have ident : materialize (s := s) (n := n) keys = id := funext (materialize_eq keys)
    simp only [next, ident, List.map_id]
    rfl
  rw [same]
  exact expand_covers keys p _ ((TableNarrowing.atPoint u bound (TableNarrowing.groups u bound vars)
    keys p).covers (tracks hp))

/-- The work charged for narrowing a point: the positions of its input images
and values against the rules (`FrontierWork.cost`). -/
private def pointCost (rs : List (Equation s)) (keys : List Variable) (p : Point s n) : Nat :=
  FrontierWork.cost rs ((keys.map p.assignment.image) ++ List.ofFn p.value)

/-- Certify the points found as the variants of the query: they are closed
under narrowing (`accounted`), each terminal point's values are the normal
forms of the query under its substitution (`replays`), and the values of every
two of them agree on every common instance of their inputs (`compatible`).
It charges the narrowing of every point once more for the closure check. -/
def certify (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (w : Head s → Nat) (query : Fin n → Term s) (states : List (Point s n)) (seeded : seed query ∈ states) :
    Work (Option {answers // Reply (ruleRoot rs) (List.ofFn query) answers}) := do
  let keys := keysOf query
  let kept := states.filter (terminal rs keys)
  let rows := kept.map (Point.answer · keys)
  Work.charge (states.map (pointCost rs keys)).sum
  if tracks : states.all (tracked keys) then
    if closed : accounted rs keys states (next bound vars keys) then
      if nonempty : !rows.isEmpty then
        let ⟨replayed,replies⟩ ← Work.allP kept (replays bound w query)
        if hr : replayed then
          have row (p) (hp : p ∈ kept) := row_correct bound vars query p
            (List.mem_filter.mp hp).2 (replies hr p hp)
          let ⟨agree,agrees⟩ ← compatible bound vars keys kept
          if ha : agree then
            have family : CompleteVariants (ruleRoot rs) (List.ofFn query) rows :=
              ⟨fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).1,
               covered bound vars query states seeded _ (fun p hp => successors bound vars keys p
                 (List.all_eq_true.mp tracks p hp)) closed⟩
            pure (some ⟨rows,⟨⟨family,by simpa using nonempty,
              fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).2.1,
              fun a ha => by obtain ⟨p,h,rfl⟩ := List.mem_map.mp ha; exact (row p h).2.2⟩,
              unique_of_checked query kept family (agrees ha)⟩⟩)
          else pure none
        else pure none
      else pure none
    else pure none
  else pure none

/-- The size of a point: the nodes of its input images and of its values. -/
private def pointSize (keys : List Variable) (p : Point s n) : Nat :=
  ((keys.map fun v => FiniteOccurs.nodes (p.assignment.image v)) ++
    (List.ofFn p.value).map FiniteOccurs.nodes).sum

/-- A state of the search: the points found, the last layer of them, and the
seed among them; with, for charging, the total size of the points found and
the number of successors computed so far. -/
private structure Layer (query : Fin n → Term s) where
  states : List (Point s n)
  frontier : List (Point s n)
  seeded : seed query ∈ states
  size : Nat
  expansions : Nat

/-- One layer of the breadth-first search: narrow the frontier, charging each
point's narrowing and each successor, and keep the normal successors that no
point found subsumes, charging each comparison by the size of the points
found. With none left, certify the points found, charging the comparisons of
the closure check the same way. -/
private def layer (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (w : Head s → Nat) (query : Fin n → Term s) (l : Layer query) :
    Work (Layer query ⊕ Option {answers // Reply (ruleRoot rs) (List.ofFn query) answers}) := do
  let keys := keysOf query
  Work.charge (l.frontier.map (pointCost rs keys)).sum
  let expanded := l.frontier.flatMap (next bound vars keys)
  Work.charge expanded.length
  -- A successor with a reducible input image needs no member: `accounted`
  -- passes it, so it is not kept and not expanded.
  let children := expanded.filter fun p => keys.all fun v => normal rs (p.assignment.image v)
  let compared := l.size + l.states.length + (children.map (pointSize keys)).sum + children.length
  Work.charge (children.length * compared)
  let subsumes := fun (a b : Point s n) =>
    ReferenceVariantFolding.subsumes keys.attach (List.finRange n) (a.row keys) (b.row keys)
  -- Fold the new layer before expanding it. Closure is certified against
  -- every unpruned successor, including redundant sort refinements.
  let fresh := children.foldl (init := []) fun kept child =>
    if l.states.any (subsumes · child) || kept.any (subsumes · child) then kept
    else child :: kept.filter (fun p => !subsumes child p)
  let expansions := l.expansions + expanded.length
  if fresh.isEmpty then
    Work.charge (expansions * (l.size + l.states.length))
    return .inr (← certify bound vars w query l.states l.seeded)
  else
    return .inl ⟨fresh ++ l.states,fresh,List.mem_append_right _ l.seeded,
      l.size + (fresh.map (pointSize keys)).sum,expansions⟩

/-- The breadth-first search for the variants of the query, layer after layer
until no new point is found or the counter runs out (`Work.loop`). -/
private def search (bound : ReferenceReduction.Bound rs) (vars : Normalized (ruleRoot rs) Substitution.identity)
    (w : Head s → Nat) (query : Fin n → Term s) :
    Work (Option {answers // Reply (ruleRoot rs) (List.ofFn query) answers}) :=
  Work.loop (layer bound vars w query)
    ⟨[seed query],[seed query],List.mem_cons_self,pointSize (keysOf query) (seed query),0⟩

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

/-- A certified family of variants of the query, or `none`, in the work
counter. Each reduction it runs has the depth `SymbolWeight.depth w` gives
it, which bounds every path once the rules decrease `w`; the search for the
variants is bounded by the counter alone. -/
def solve (rules : List (Equation s)) (w : Head s → Nat) (query : List (Term s)) :
    Work (Option {answers // Reply (ruleRoot rules) query answers}) :=
  if hb : CheckedReduction.rangeBound rules then
    if hv : rules.all (fun r => nonvar r.lhs) then do
      -- A successful reconstruction needs an unambiguous replay. Check
      -- the input tuple before invoking potentially branching narrowing.
      let reduced ← Work.all query fun t => do
        let ⟨o,_⟩ ← CheckedReduction.runWork rules (SymbolWeight.depth w t) t
        pure o.isSome
      if !reduced then return none
      let out ← search ((CheckedReduction.rangeBound_iff rules).mp hb) (varsNormal rules hv) w
        (fun i : Fin query.length => query[i])
      return out.map fun a => ⟨a.val,by simpa using a.property⟩
    else pure none
  else pure none

end TamarinAlgebra.CheckedVariants
