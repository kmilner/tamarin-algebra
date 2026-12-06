import TamarinAlgebra.AC.System.ActiveAC
import TamarinAlgebra.Rewrite.Tables.ConstructorPresentation
import TamarinAlgebra.Rewrite.Tables.TablePresentation
import TamarinAlgebra.Rewrite.Tables.DefinedPatterns

/-! Compose presentations by their declared heads. Every component sees the entire
combined rewrite relation. Rows outside these heads use the ordinary constructor
criterion. Exact inventories prevent one component from hiding a competing rule. -/
namespace TamarinAlgebra.PresentationComponents
open Rewriting ConstructorVariants MaudeOperations ShortVariantPaths
variable {s : Signature}

structure Part (s : Signature) where
  owns : Head s → Bool
  rows : Problem s

def claimed (ps : List (Part s)) (h : Head s) := ps.any fun p => p.owns h

def extras (ps : List (Part s)) (rs : Problem s) := rs.filter fun r => !claimed ps (head r.lhs)

def table (ps : List (Part s)) (rs : Problem s) := ps.flatMap Part.rows ++ extras ps rs

structure Inventory (p : Part s) (rs : Problem s) : Prop where
  present : ∀ r ∈ p.rows, r ∈ rs
  only : ∀ r ∈ rs, p.owns (head r.lhs) → r ∈ p.rows

def FreeBound (rs : Problem s) (f : s.FreeSym) := ∃ k, ∀ xs, (∀ i, Normal (ruleRoot rs) (xs i)) →
  ∃ u, Path (ruleRoot rs) k (.free f xs) u ∧ Normal (ruleRoot rs) u

def CommBound (rs : Problem s) (f : s.CSym) := ∃ k, ∀ a b, Normal (ruleRoot rs) a → Normal (ruleRoot rs) b →
  ∃ u, Path (ruleRoot rs) k (.comm f a b) u ∧ Normal (ruleRoot rs) u

def Local (rs : Problem s) (h : Head s) : Prop :=
  match h with
  | .free f => (∀ r ∈ rs, head r.lhs = .free f → NormalAlgebra.UniqueRow rs r) ∧ FreeBound rs f
  | .comm f => (∀ r ∈ rs, head r.lhs = .comm f → NormalAlgebra.UniqueRow rs r) ∧ CommBound rs f
  | .ac f => Nonempty (ActiveAC.Operator rs f)
  | _ => False

/-- A component whose local obligations use only its inventory and the complete table. -/
structure Independent (s : Signature) extends Part s where
  localProof : ∀ {rs}, Inventory toPart rs → (∀ r ∈ rs, Application r.lhs) →
    ∀ h ∈ ruleHeads rs, owns h → Local rs h

variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private def exactRows (p : Part s) (rs : Problem s) : Bool := rs.all fun r =>
  !p.owns (head r.lhs) || p.rows.any fun q => r.lhs == q.lhs && r.rhs == q.rhs

/-- What the row check shows of a row of a table of applications that is
range restricted. -/
def RowFacts (rs : Problem s) (r : Equation s) : Prop :=
  r ∈ rs → ReferenceReduction.Bound rs → (∀ q ∈ rs, Application q.lhs) →
    (SubtermVariants.ResultRow rs r ∨ SubtermVariants.RowPaths rs r) ∧ NormalAlgebra.UniqueRow rs r

/-- The row check of a row no component claims, in the work counter: a
structural test that needs no work (`ConstructorRows.freeRow`), the other
structural tests (`ConstructorRows.checkedRowWork`), or a closed family of
variants of the left side (`DefinedPatterns.frontier`). Reductions have the
depth `SymbolWeight.depth w` gives them. -/
def checkOther (rs : Problem s) (w : Head s → Nat) (r : Equation s) : Work {ok : Bool // ok → RowFacts rs r} :=
  if free : ConstructorRows.freeRow rs r then
    pure ⟨true,fun _ mem scope apps =>
      let h := ConstructorRows.checkedRow_sound mem scope apps (ConstructorRows.checkedRow_of_free free (fun _ => 0))
      ⟨.inl h.1,h.2⟩⟩
  else do
    let ⟨structural,e⟩ ← ConstructorRows.checkedRowWork rs w r
    if yes : structural then
      pure ⟨true,fun _ mem scope apps =>
        let h := ConstructorRows.checkedRow_sound mem scope apps (e ▸ yes)
        ⟨.inl h.1,h.2⟩⟩
    else do
      match ← DefinedPatterns.frontier rs w r with
      | some ⟨_,reply⟩ => pure ⟨true,fun _ _ _ _ =>
          ⟨.inr (bounded_paths_of_complete_variants reply.complete),DefinedPatterns.unique_of_reply reply⟩⟩
      | none => pure ⟨false,nofun⟩

/-- The row check of the rows of `rs` that no component claims (`checkOther`),
one after another in one work counter. -/
def rows (ps : List (Part s)) (rs : Problem s) (w : Head s → Nat) :
    Work {ok : Bool // ok → ∀ r ∈ rs, claimed ps (head r.lhs) = false → RowFacts rs r} :=
  Work.allP rs fun r =>
    if owned : claimed ps (head r.lhs) then pure ⟨true,fun _ no => by simp [owned] at no⟩
    else do
      let ⟨ok,facts⟩ ← checkOther rs w r
      pure ⟨ok,fun yes _ => facts yes⟩

/-- The row check passes with every counter when every row is claimed. -/
theorem rows_always {ps : List (Part s)} {rs : Problem s} {w : Head s → Nat}
    (owned : ∀ r ∈ rs, claimed ps (head r.lhs) = true) : (rows ps rs w).Always := by
  apply Work.allP_always
  intro r hr
  simp only [owned r hr, ↓reduceDIte]
  exact Work.always_pure _

/-- The presentation of `rs` by the parts `ps` passes: every left side is an
application of a free or commutative symbol or of an AC symbol a part claims,
the parts' rows are those of the table, the rules keep sorts and decrease the
weight `weights` proposes, and the rows no part claims pass the row check
within the work counter `fuel` (`rows`). -/
def accepts (ps : List (Part s)) (weights : Problem s → Head s → Nat) (fuel : Nat) (rs : Problem s) : Bool :=
  let whole := table ps rs
  whole.all (fun r => match r.lhs with
      | .free .. | .comm .. => true | .ac f .. => claimed ps (.ac f) | _ => false) &&
    (ps.isEmpty || TablePresentation.Agrees rs whole) && ps.all (fun p => exactRows p whole) &&
    TableDecrease.sorted whole && SymbolWeight.decreasing (weights whole) whole &&
    (rows ps whole (weights whole)).passes fuel

/-- The checks of `accepts` other than the row check, on the table `whole` of
`rs` with the weight `w`: they spend no work. -/
def shaped (ps : List (Part s)) (rs whole : Problem s) (w : Head s → Nat) : Bool :=
  whole.all (fun r => match r.lhs with
      | .free .. | .comm .. => true | .ac f .. => claimed ps (.ac f) | _ => false) &&
    (ps.isEmpty || TablePresentation.Agrees rs whole) && ps.all (fun p => exactRows p whole) &&
    TableDecrease.sorted whole && SymbolWeight.decreasing w whole

/-- `accepts` is `shaped` and then the row check. -/
theorem accepts_shaped (ps : List (Part s)) (weights : Problem s → Head s → Nat) (fuel : Nat) (rs : Problem s) :
    accepts ps weights fuel rs = (shaped ps rs (table ps rs) (weights (table ps rs)) &&
      (rows ps (table ps rs) (weights (table ps rs))).passes fuel) :=
  rfl

/-- `accepts` reads the weights only at the table it checks. -/
theorem accepts_table_weights (ps : List (Part s)) (weights : Problem s → Head s → Nat) (fuel : Nat)
    (rs : Problem s) : accepts ps weights fuel rs = accepts ps (fun _ => weights (table ps rs)) fuel rs :=
  rfl

/-- A presentation accepted with a counter is accepted with every larger one. -/
theorem accepts_mono {ps : List (Part s)} {weights : Problem s → Head s → Nat} {fuel fuel' : Nat} {rs : Problem s}
    (ok : accepts ps weights fuel rs) (le : fuel ≤ fuel') : accepts ps weights fuel' rs := by
  simp only [accepts, Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,Work.passes_mono ok.2 le⟩

/-- A table of free applications without components is accepted when it is
sorted, the proposed weights decrease and every rule passes a structural row
test that needs no work, with every counter. -/
theorem accepts_of_checked {weights : Problem s → Head s → Nat} {fuel : Nat} {rs : Problem s}
    (apps : ∀ r ∈ rs, ∃ f xs, r.lhs = .free f xs) (sorted : TableDecrease.sorted rs = true)
    (dec : SymbolWeight.decreasing (weights rs) rs = true)
    (free : ∀ r ∈ rs, ConstructorRows.freeRow rs r = true) :
    accepts [] weights fuel rs = true := by
  have all : rs.filter (fun _ => true) = rs := List.filter_eq_self.mpr (by simp)
  have whole : table [] rs = rs := by simp [table,extras,claimed,all]
  have checked : (rows [] rs (weights rs)).Always := by
    apply Work.allP_always
    intro r hr
    simp only [claimed, List.any_nil, Bool.false_eq_true, ↓reduceDIte, checkOther, free r hr]
    intro n
    exact ⟨_,n,rfl,rfl⟩
  unfold accepts
  simp only [whole,List.isEmpty_nil,Bool.true_or,List.all_nil,Bool.and_true,sorted,dec,
    Bool.and_eq_true,List.all_eq_true]
  refine ⟨fun r hr => ?_,by rw [whole]; exact Work.passes_of_always checked fuel⟩
  obtain ⟨f,xs,shape⟩ := apps r hr
  rw [shape]

structure Evidence (ps : List (Part s)) (rs : Problem s) : Prop where
  agrees : TablePresentation.Agrees rs (table ps rs)
  pres : NormalAlgebra.Presentation (table ps rs)
  scope : ReferenceReduction.Bound (table ps rs)
  inventory : ∀ p ∈ ps, Inventory p (table ps rs)
  activeAC : ∀ f, Head.ac f ∈ ruleHeads (table ps rs) → claimed ps (.ac f)
  other : ∀ r ∈ table ps rs, claimed ps (head r.lhs) = false →
    (SubtermVariants.ResultRow (table ps rs) r ∨ SubtermVariants.RowPaths (table ps rs) r) ∧ NormalAlgebra.UniqueRow (table ps rs) r

theorem evidence {ps : List (Part s)} {rs w fuel} (ok : accepts ps w fuel rs) : Evidence ps rs := by
  obtain ⟨⟨⟨⟨⟨apps,agree⟩,parts⟩,sorts⟩,dec⟩,checked⟩ := by simpa only [accepts,Bool.and_eq_true] using ok
  have facts := Work.passes_sound checked
  have bound := SymbolWeight.bound dec
  have app r (mem : r ∈ table ps rs) : Application r.lhs := by
    have hit := List.all_eq_true.mp apps r mem
    cases h : r.lhs <;> simp_all [Application]
  have same : TablePresentation.Agrees rs (table ps rs) := by
    rcases Bool.or_eq_true_iff.mp agree with empty | yes
    · obtain rfl := List.isEmpty_iff.mp empty
      have all : rs.filter (fun _ => true) = rs := List.filter_eq_self.mpr (by simp)
      simpa [table,extras,claimed,all] using TablePresentation.agrees_self rs
    · exact yes
  refine ⟨same,⟨app,SymbolWeight.terminating dec,TableDecrease.sortPreserving sorts⟩,bound,?_,?_,?_⟩
  · intro p hp
    refine ⟨fun r hr => List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,hp,hr⟩),?_⟩
    intro r hr owned
    have hit := List.all_eq_true.mp (List.all_eq_true.mp parts p hp) r hr
    simp only [owned,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨q,mem,l,k⟩ := hit
    obtain rfl : r = q := by cases r; cases q; congr
    exact mem
  · intro f used
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp used
    have hit := List.all_eq_true.mp apps r hr
    cases src : r.lhs <;> simp [src,head,headModel,Model.eval] at eq hit
    exact eq ▸ hit
  · intro r hr outside
    exact facts r hr outside hr bound app

theorem Evidence.complete {ps : List (Part s)} {rs} (e : Evidence ps rs)
    (heads : ∀ p ∈ ps, ∀ h ∈ ruleHeads (table ps rs), p.owns h → Local (table ps rs) h) :
    ReferenceReduction.Bound rs ∧ CanonicalPresentation (ruleRoot rs) ∧ FiniteVariantProperty (ruleRoot rs) := by
  classical
  let whole := table ps rs
  have supplied {h} (active : h ∈ ruleHeads whole) (yes : claimed ps h) : Local whole h := by
    obtain ⟨p,hp,hh⟩ := List.any_eq_true.mp yes
    exact heads _ hp _ active hh
  have atRow (r) (hr : r ∈ whole) : head r.lhs ∈ ruleHeads whole := List.mem_map_of_mem hr
  have ctor {r} (hr : r ∈ whole) {h} (same : head r.lhs = h) (no : claimed ps h = false) :=
    e.other r hr (same ▸ no)
  obtain ⟨can,fvp⟩ := ActiveAC.complete_of_bounds e.pres e.scope (by
    intro f active
    exact Classical.choice (supplied active (e.activeAC f active))) (by
    intro r hr notAC
    cases yes : claimed ps (head r.lhs) with
    | false => exact (e.other r hr yes).2
    | true =>
      have localHead := supplied (atRow r hr) yes
      cases h : head r.lhs with
      | var | atom => simp [h,Local] at localHead
      | ac f => exact (notAC f h).elim
      | free f | comm f => rw [h] at localHead; exact localHead.1 r hr h) (by
    intro can f
    by_cases h : Head.free f ∈ ruleHeads whole ∧ claimed ps (.free f)
    · exact (supplied h.1 h.2).2
    · exact SubtermVariants.free_paths_bound e.scope can e.pres.apps f (fun r hr hd =>
        (ctor hr hd (Bool.eq_false_iff.mpr (fun yes => h ⟨hd ▸ atRow r hr,yes⟩))).1)) (by
    intro can f
    by_cases h : Head.comm f ∈ ruleHeads whole ∧ claimed ps (.comm f)
    · exact (supplied h.1 h.2).2
    · exact SubtermVariants.comm_paths_bound e.scope can e.pres.apps f (fun r hr hd =>
        (ctor hr hd (Bool.eq_false_iff.mpr (fun yes => h ⟨hd ▸ atRow r hr,yes⟩))).1))
  exact ⟨TablePresentation.bound_of_agrees e.agrees e.scope,
    (TablePresentation.canonical_iff e.agrees).mpr can,(TablePresentation.finite_iff e.agrees).mpr fvp⟩

theorem independent_complete {parts : List (Independent s)} {rs weights fuel}
    (ok : accepts (parts.map Independent.toPart) weights fuel rs) :
    ReferenceReduction.Bound rs ∧ CanonicalPresentation (ruleRoot rs) ∧ FiniteVariantProperty (ruleRoot rs) := by
  let facts := evidence ok
  apply facts.complete
  intro p hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  exact c.localProof (facts.inventory _ (List.mem_map_of_mem hc)) facts.pres.apps

end TamarinAlgebra.PresentationComponents
