import TamarinAlgebra.Rewrite.Tables.CertifiedTable
import TamarinAlgebra.Rewrite.Tables.RefutedTable

/-! Why `CertifiedTable.admits` refuses a table: a second traversal of the
checks of each strategy of the certifier (`CertifiedTable.strategies`), which
names the first check that fails and the row it fails on. It is advice, tied
to the certifier by two theorems: it reports acceptance exactly when the
certifier accepts (`explain_accepted`), and a refusal it calls independent of
the budget is one at every budget (`explain_rejected`).

The checks of `PresentationComponents.accepts` other than the row check
(`checkOther`) read no budget, and so a failure of one of them is a failure at
every budget. The row check is a structural test or a bounded search for the
variants of the left side. A failed row check is independent of the budget
when the check fails in a way no budget changes (`rowRefuted`, which reruns the
bounded parts and records whether a limit stopped them; `otherRow_of_refuted`),
and is reported as budgeted only when, on every row that fails it, a limit of
the budget stopped the check (`acceptsFailure_budgeted`). A failed row check is
reported as a failure of confluence when the refuter of `RefutedTable` finds
two normal forms of a left side, which no budget can certify. -/
namespace TamarinAlgebra.CertifiedTableReport
open Rewriting ConstructorVariants

/-- The checks of the certifier that a refusal is reported against. -/
inductive Check where
  /-- The Diffie–Hellman rules were recognised, but their variables are not
  three distinct variables of sort msg, so the DH presentation does not apply. -/
  | dhVariables
  /-- The left side of a rule is not an application of a free or commutative
  symbol, nor an application of an AC symbol that a recognised component
  (Diffie–Hellman, exclusive or, a user AC symbol with its unit) accounts for:
  for instance a variable, or a product of an AC symbol no component owns. -/
  | ruleShape
  /-- A variable occurs more often on the right side of a rule than on its left
  side: a variable of the right side missing from the left side (the rule is
  not range restricted), or a rule that copies a variable. -/
  | variables
  /-- The right side of a rule may have a sort that its left side does not
  have: the rule does not preserve sorts. -/
  | sorts
  /-- The rules are not, modulo the C and AC laws, the rules of the recognised
  components (Diffie–Hellman, exclusive or, bilinear pairing, user AC units)
  and the other rules of the theory: a rule a component needs is missing, or
  the theory has a rule the presentation does not have. -/
  | components
  /-- A rule whose left side is headed by a symbol a recognised component owns
  is not one of the rules of that component. -/
  | inventory
  /-- The rule does not decrease the weights of symbols the certifier proposed
  for the table, so termination is not shown: the rules may not terminate, or
  need an order this certifier does not try. -/
  | weight
  /-- For a rule outside the recognised components, the certifier did not show
  that each instance of its left side by normal forms has one normal form and
  finitely many variants: no structural test applies (projection, ground
  result, constructor overlap) and the bounded search for the variants of the
  left side did not close. The ground-result test and the search spend the
  budget. The failure is budgeted when one of their limits stopped them (the
  depth of a reduction or of the search, its credits, the work allowance of a
  layer or of a unification), and independent of the budget otherwise: for
  instance, two rows of the closed set of variants give different irreducible
  values on a common instance of their inputs. Some limits of the check do not
  depend on the budget (the work allowance of each reduction, the depth a
  size-decreasing table gives it, the size of the overlaps the ground-result
  test unifies); a failure at one of them is a failure at every budget, and is
  reported as one. -/
  | rowCheck
  /-- The left side of a rule has two irreducible reducts that differ modulo
  the C and AC laws (found by the search of `tamarin_theory_refute` within the
  budget): the rules are not confluent, and no budget certifies them. -/
  | confluence
  /-- The table of the theory does not decode. -/
  | decoding
  deriving DecidableEq, Repr, Inhabited

/-- A failed check: which, the row of the table it failed on when it is about
one row, and whether it spends the budget. -/
structure Failure (s : Signature) where
  check : Check
  row : Option (Equation s)
  budgeted : Bool

/-- What `explain` reports on a table. -/
inductive Outcome (s : Signature) where
  | accepted
  /-- A check that spends the budget failed because a limit of the budget
  stopped it; a larger budget may pass it, or may not. -/
  | outOfBudget (f : Failure s)
  /-- No budget passes the table. -/
  | rejected (f : Failure s)

section
variable {α : Type}

/-- The first member that fails `p`. -/
def firstFailing (p : α → Bool) (l : List α) : Option α := l.find? fun a => !p a

theorem firstFailing_none {p : α → Bool} {l : List α} : firstFailing p l = none ↔ l.all p = true := by
  simp [firstFailing, List.all_eq_true]

/-- `a`, or else `b ()`. -/
def first (a : Option α) (b : Unit → Option α) : Option α :=
  match a with
  | some x => some x
  | none => b ()

theorem first_none {a : Option α} {b : Unit → Option α} : first a b = none ↔ a = none ∧ b () = none := by
  cases a <;> simp [first]

end

variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-! ### `PresentationComponents.accepts`, check by check -/

/-- The shape of a left side that `PresentationComponents.accepts` admits. -/
def shapeOK (ps : List (PresentationComponents.Part s)) (r : Equation s) : Bool :=
  match r.lhs with
  | .free .. | .comm .. => true
  | .ac f .. => PresentationComponents.claimed ps (.ac f)
  | _ => false

/-- A row of `a` has a counterpart in `b` (`TablePresentation.Agrees`). -/
def present (b : Problem s) (r : Equation s) : Bool :=
  b.any fun t => ReferenceMatching.equal r.lhs t.lhs && ReferenceMatching.equal r.rhs t.rhs

/-- A row that a part owns is one of its rows. -/
def ownRow (p : PresentationComponents.Part s) (r : Equation s) : Bool :=
  !p.owns (head r.lhs) || p.rows.any fun q => r.lhs == q.lhs && r.rhs == q.rhs

/-- The row check, which spends the budget. -/
def otherRow (ps : List (PresentationComponents.Part s)) (whole : Problem s) (fuel : Nat) (r : Equation s) :
    Bool :=
  PresentationComponents.claimed ps (head r.lhs) ||
    (ConstructorRows.checkedRow whole fuel r || (DefinedPatterns.frontier whole fuel r).isSome)

/-- The weight decreases along the rule. -/
def lighter (w : Head s → Nat) (r : Equation s) : Bool :=
  decide (SymbolWeight.rank w r.rhs < SymbolWeight.rank w r.lhs)

/-- The checks of `PresentationComponents.accepts` that read no budget. -/
def fixedChecks (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (rs : Problem s) : Bool :=
  let whole := PresentationComponents.table ps rs
  whole.all (shapeOK ps) && whole.all TableDecrease.nonduplicating && TableDecrease.sorted whole &&
    (ps.isEmpty || (rs.all (present whole) && whole.all (present rs))) &&
    ps.all (fun p => whole.all (ownRow p)) && whole.all (lighter w)

theorem accepts_split (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (fuel : Nat)
    (rs : Problem s) :
    PresentationComponents.accepts ps (fun _ => w) fuel rs =
      (fixedChecks ps w rs && (PresentationComponents.table ps rs).all
        (otherRow ps (PresentationComponents.table ps rs) fuel)) := by
  have unfolded : PresentationComponents.accepts ps (fun _ => w) fuel rs =
      let whole := PresentationComponents.table ps rs
      (whole.all (shapeOK ps) && (ps.isEmpty || (rs.all (present whole) && whole.all (present rs))) &&
        ps.all (fun p => whole.all (ownRow p)) && TableDecrease.sorted whole &&
        SymbolWeight.decreasing w whole && whole.all (otherRow ps whole fuel)) := rfl
  rw [unfolded]
  dsimp only [fixedChecks]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, SymbolWeight.decreasing, List.all_eq_true, lighter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, dec⟩, rows⟩
    exact ⟨⟨⟨⟨⟨⟨shape, fun r hr => (dec r hr).2⟩, sorted⟩, agree⟩, own⟩, fun r hr => (dec r hr).1⟩, rows⟩
  · rintro ⟨⟨⟨⟨⟨⟨shape, dup⟩, sorted⟩, agree⟩, own⟩, light⟩, rows⟩
    exact ⟨⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, fun r hr => ⟨light r hr, dup r hr⟩⟩, rows⟩

/-- The first check of `fixedChecks` that fails. -/
def fixedFailure (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (rs : Problem s) :
    Option (Failure s) :=
  let whole := PresentationComponents.table ps rs
  let fail (c : Check) (row : Option (Equation s)) : Failure s := ⟨c, row, false⟩
  first ((firstFailing (shapeOK ps) whole).map (fail .ruleShape ∘ some)) fun _ =>
  first ((firstFailing TableDecrease.nonduplicating whole).map (fail .variables ∘ some)) fun _ =>
  first ((firstFailing TableDecrease.sortRule whole).map (fail .sorts ∘ some)) fun _ =>
  first (if ps.isEmpty || (rs.all (present whole) && whole.all (present rs)) then none
    else some (fail .components (first (firstFailing (present whole) rs) fun _ =>
      firstFailing (present rs) whole))) fun _ =>
  first ((ps.find? fun p => !whole.all (ownRow p)).map fun p =>
    fail .inventory (firstFailing (ownRow p) whole)) fun _ =>
  (firstFailing (lighter w) whole).map (fail .weight ∘ some)

theorem fixedFailure_none {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {rs : Problem s} :
    fixedFailure ps w rs = none ↔ fixedChecks ps w rs = true := by
  dsimp only [fixedFailure, fixedChecks]
  simp only [first_none, Option.map_eq_none_iff, firstFailing_none, TableDecrease.sorted,
    Bool.and_eq_true, List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · rintro ⟨shape, dup, sorted, agree, own, light⟩
    refine ⟨⟨⟨⟨⟨shape, dup⟩, sorted⟩, ?_⟩, ?_⟩, light⟩
    · split at agree
      · assumption
      · cases agree
    · exact List.all_eq_true.mpr own
  · rintro ⟨⟨⟨⟨⟨shape, dup⟩, sorted⟩, agree⟩, own⟩, light⟩
    refine ⟨shape, dup, sorted, ?_, List.all_eq_true.mp own, light⟩
    simp [agree]

/-- The row check fails at every budget (`otherRow_of_refuted`): no component
claims the row, no structural test applies, the ground-result test fails in a
way no depth changes (`ConstructorRows.groundRowRefuted`), and so does the
search for the variants of the left side (`CheckedVariants.solveRefuted`). -/
def rowRefuted (ps : List (PresentationComponents.Part s)) (whole : Problem s) (fuel : Nat) (r : Equation s) :
    Bool :=
  !PresentationComponents.claimed ps (head r.lhs) &&
    (!ConstructorRows.projectionRow whole r && ConstructorRows.groundRowRefuted whole fuel r &&
      !ConstructorRows.overlapRow whole r) &&
    CheckedVariants.solveRefuted whole [r.lhs] fuel

theorem otherRow_of_refuted {ps : List (PresentationComponents.Part s)} {whole : Problem s} {fuel : Nat}
    {r : Equation s} (h : rowRefuted ps whole fuel r) (fuel' : Nat) : otherRow ps whole fuel' r = false := by
  unfold rowRefuted at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨unclaimed, ⟨⟨projection, ground⟩, overlap⟩⟩, search⟩ := h
  unfold otherRow ConstructorRows.checkedRow DefinedPatterns.frontier
  rw [unclaimed, projection, overlap, ConstructorRows.groundRow_of_refuted ground fuel',
    CheckedVariants.solve_of_refuted search fuel' fuel']
  rfl

/-- The first check of `PresentationComponents.accepts` that fails. A failed
row check is reported independent of the budget on the first row whose check
fails at every budget (`rowRefuted`), if there is one, and otherwise as
budgeted on the first row whose check fails. -/
def acceptsFailure (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (fuel : Nat)
    (rs : Problem s) : Option (Failure s) :=
  let whole := PresentationComponents.table ps rs
  first (fixedFailure ps w rs) fun _ =>
    match whole.find? (fun r => !otherRow ps whole fuel r && rowRefuted ps whole fuel r) with
    | some r => some ⟨.rowCheck, some r, false⟩
    | none => (firstFailing (otherRow ps whole fuel) whole).map fun r => ⟨.rowCheck, some r, true⟩

theorem acceptsFailure_none {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} :
    acceptsFailure ps w fuel rs = none ↔ PresentationComponents.accepts ps (fun _ => w) fuel rs = true := by
  rw [accepts_split]
  simp only [acceptsFailure, first_none, fixedFailure_none, Bool.and_eq_true]
  apply and_congr_right
  intro _
  split
  · rename_i r found
    have hit := List.find?_some found
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
    have failing := hit.1
    simp only [reduceCtorEq, false_iff, List.all_eq_true]
    intro all
    have := all r (List.mem_of_find?_eq_some found)
    rw [failing] at this
    cases this
  · simp only [Option.map_eq_none_iff, firstFailing_none]

/-- A failure that spends no budget is a failure at every budget. -/
theorem acceptsFailure_fixed {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} {f : Failure s} (h : acceptsFailure ps w fuel rs = some f) (fixed : f.budgeted = false)
    (fuel' : Nat) : PresentationComponents.accepts ps (fun _ => w) fuel' rs = false := by
  cases hf : fixedFailure ps w rs with
  | some _ =>
    have stuck : fixedChecks ps w rs = false :=
      Bool.eq_false_iff.mpr fun ok => by simp [fixedFailure_none.mpr ok] at hf
    rw [accepts_split, stuck, Bool.false_and]
  | none =>
    simp only [acceptsFailure, hf, first] at h
    split at h
    · rename_i r found
      have hit := List.find?_some found
      simp only [Bool.and_eq_true] at hit
      have refuted := hit.2
      rw [accepts_split, Bool.and_eq_false_iff]
      right
      exact List.all_eq_false.mpr ⟨r, List.mem_of_find?_eq_some found,
        by simp [otherRow_of_refuted refuted fuel']⟩
    · obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
      cases fixed

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem first_some {α : Type} {a : Option α} {b : Unit → Option α} {x : α} (h : first a b = some x) :
    a = some x ∨ b () = some x := by
  cases a <;> simp_all [first]

private theorem fixedFailure_budgeted {ps : List (PresentationComponents.Part s)} {w : Head s → Nat}
    {rs : Problem s} {f : Failure s} (h : fixedFailure ps w rs = some f) : f.budgeted = false := by
  unfold fixedFailure at h
  dsimp only at h
  rcases first_some h with h | h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  rcases first_some h with h | h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  rcases first_some h with h | h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  rcases first_some h with h | h
  · split at h
    · cases h
    · cases h; rfl
  rcases first_some h with h | h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

/-- A failure reported as budgeted is a failed row check, and no failing row's
check fails at every budget in a way `rowRefuted` finds: each failing row
stopped at a limit of the budget (see `CheckedVariants.solveRefuted` and
`ConstructorRows.groundRowRefuted` for the limits). -/
theorem acceptsFailure_budgeted {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} {f : Failure s} (h : acceptsFailure ps w fuel rs = some f) (budgeted : f.budgeted = true) :
    f.check = .rowCheck ∧ ∀ r ∈ PresentationComponents.table ps rs,
      otherRow ps (PresentationComponents.table ps rs) fuel r = false →
        rowRefuted ps (PresentationComponents.table ps rs) fuel r = false := by
  cases hf : fixedFailure ps w rs with
  | some g =>
    simp only [acceptsFailure, hf, first] at h
    cases h
    rw [fixedFailure_budgeted hf] at budgeted
    cases budgeted
  | none =>
    simp only [acceptsFailure, hf, first] at h
    split at h
    · cases h
      cases budgeted
    · rename_i none_
      obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, fun q mem failing => ?_⟩
      have := List.find?_eq_none.mp none_ q mem
      simpa [failing] using this

/-! ### The strategies -/

variable {d : TotalUnifyWire.Dictionary}

/-- The first check of a strategy that fails. -/
def strategyFailure (st : CertifiedTable.Strategy d) (fuel : Nat) : Option (Failure (TableAmbient.sig d)) :=
  if st.ready then acceptsFailure st.parts st.weight fuel st.rows
  else some ⟨.dhVariables, none, false⟩

theorem strategyFailure_none {st : CertifiedTable.Strategy d} {fuel : Nat} :
    strategyFailure st fuel = none ↔ st.passes fuel = true := by
  unfold strategyFailure CertifiedTable.Strategy.passes
  cases st.ready <;> simp [acceptsFailure_none]

theorem strategyFailure_fixed {st : CertifiedTable.Strategy d} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : strategyFailure st fuel = some f) (fixed : f.budgeted = false) (fuel' : Nat) :
    st.passes fuel' = false := by
  unfold strategyFailure at h
  unfold CertifiedTable.Strategy.passes
  cases ready : st.ready
  · rfl
  · simp only [ready, ite_true] at h
    simp only [Bool.true_and]
    exact acceptsFailure_fixed h fixed fuel'

/-! ### The refuter -/

/-- A rule whose left side has two normal forms that differ modulo the C and
AC laws, found by the search of `RefutedTable.refutes` with allowance `work`. -/
def refutation (rs : Problem s) (work : Nat) : Option (Equation s) :=
  if CheckedReduction.rangeBound rs then rs.find? fun r => RefutedTable.conflict rs work r.lhs else none

theorem refutation_refutes {rs : Problem s} {work : Nat} {r : Equation s} (h : refutation rs work = some r) :
    RefutedTable.refutes rs work = true := by
  unfold refutation at h
  split at h
  · rename_i bound
    unfold RefutedTable.refutes RefutedTable.candidates
    simp only [bound, Bool.true_and, List.any_map]
    exact List.any_eq_true.mpr ⟨r, List.mem_of_find?_eq_some h, List.find?_some h⟩
  · cases h

/-! ### The table -/

/-- What the certifier makes of the table at the budget: accepted when a
strategy passes. Otherwise, when a strategy failed its row check because a limit
of the budget stopped it, `outOfBudget` with the failure of the first such
strategy, unless the refuter, with the budget as its allowance, finds a rule
with two normal forms (`rejected` with check `confluence`). When every strategy
failed a check in a way no budget changes, `rejected` with the failure of the
first strategy (the DH presentation when the rules contain DH, which is the one
meant for them); when that failure is the row check, the refuter is tried
first in the same way. -/
def explain (rs : Problem d.sig) (fuel : Nat) : Outcome (TableAmbient.sig d) :=
  let fs := (CertifiedTable.strategies rs).map (strategyFailure · fuel)
  if fs.any (·.isNone) then .accepted
  else
    let failures := fs.filterMap id
    match failures.find? (·.budgeted) with
    | some f =>
      match refutation (TableAmbient.liftRules rs) fuel with
      | some r => .rejected ⟨.confluence, some r, false⟩
      | none => .outOfBudget f
    | none =>
      match failures with
      | f :: _ =>
        if f.check = .rowCheck then
          match refutation (TableAmbient.liftRules rs) fuel with
          | some r => .rejected ⟨.confluence, some r, false⟩
          | none => .rejected f
        else .rejected f
      -- `strategies` is never empty.
      | [] => .rejected ⟨.ruleShape, none, false⟩

theorem explain_accepted (rs : Problem d.sig) (fuel : Nat) :
    explain rs fuel = .accepted ↔ CertifiedTable.admits rs fuel = true := by
  rw [CertifiedTable.admits_strategies]
  have same : ((CertifiedTable.strategies rs).map (strategyFailure · fuel)).any (·.isNone) =
      (CertifiedTable.strategies rs).any (·.passes fuel) := by
    simp only [List.any_map]
    congr 1
    funext st
    show (strategyFailure st fuel).isNone = st.passes fuel
    cases h : strategyFailure st fuel with
    | none => simp [strategyFailure_none.mp h]
    | some f =>
      have : st.passes fuel ≠ true := fun p => by simp [strategyFailure_none.mpr p] at h
      simpa using this
  unfold explain
  dsimp only
  rw [same]
  cases (CertifiedTable.strategies rs).any (·.passes fuel)
  · simp only [Bool.false_eq_true, ite_false, iff_false]
    split
    · split <;> simp
    · split
      · split
        · split <;> simp
        · simp
      · simp
  · simp

theorem explain_rejected {rs : Problem d.sig} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : explain rs fuel = .rejected f) (fuel' : Nat) : CertifiedTable.admits rs fuel' = false := by
  unfold explain at h
  dsimp only at h
  split at h
  · cases h
  · rename_i passing
    split at h
    · split at h
      · rename_i r refuted
        apply Bool.eq_false_iff.mpr
        intro accepted
        exact RefutedTable.refutes_sound (refutation_refutes refuted)
          (CertifiedTable.admits_sound accepted).2.1
      · cases h
    · rename_i none_budgeted
      rw [CertifiedTable.admits_strategies]
      apply List.any_eq_false.mpr
      intro st mem
      have failing := List.any_eq_false.mp (Bool.eq_false_iff.mpr passing) _ (List.mem_map_of_mem mem)
      cases hg : strategyFailure st fuel with
      | none => simp [hg] at failing
      | some g =>
        have fixed : g.budgeted = false := by
          have := List.find?_eq_none.mp none_budgeted g
            (List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem mem, hg⟩)
          simpa using this
        simp [strategyFailure_fixed hg fixed fuel']

theorem strategyFailure_budgeted {st : CertifiedTable.Strategy d} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : strategyFailure st fuel = some f) (budgeted : f.budgeted = true) :
    f.check = .rowCheck ∧ ∀ r ∈ PresentationComponents.table st.parts st.rows,
      otherRow st.parts (PresentationComponents.table st.parts st.rows) fuel r = false →
        rowRefuted st.parts (PresentationComponents.table st.parts st.rows) fuel r = false := by
  unfold strategyFailure at h
  split at h
  · exact acceptsFailure_budgeted h budgeted
  · cases h
    cases budgeted

/-- An `outOfBudget` explanation: the certifier refuses the table at this
budget, and some strategy failed its row check with no failing row refuted
(`strategyFailure_budgeted`): each of its failing rows stopped at a limit of
the budget. -/
theorem explain_outOfBudget {rs : Problem d.sig} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : explain rs fuel = .outOfBudget f) :
    CertifiedTable.admits rs fuel = false ∧ f.check = .rowCheck ∧
      ∃ st ∈ CertifiedTable.strategies rs, strategyFailure st fuel = some f ∧ f.budgeted = true := by
  have refused : CertifiedTable.admits rs fuel = false :=
    Bool.eq_false_iff.mpr fun ok => by simp [(explain_accepted rs fuel).mpr ok] at h
  unfold explain at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i g found
    split at h
    · cases h
    · cases h
      have budgeted : f.budgeted = true := by simpa using List.find?_some found
      obtain ⟨o, mem, hg⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp mem
      exact ⟨refused, (strategyFailure_budgeted hg budgeted).1, st, hst, hg, budgeted⟩
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h

/-- The index of a row of the ambient table among the rules of the table. -/
def ruleIndex (rs : Problem d.sig) (row : Equation (TableAmbient.sig d)) : Option Nat :=
  (TableAmbient.liftRules rs).findIdx? fun q => q.lhs == row.lhs && q.rhs == row.rhs

end TamarinAlgebra.CertifiedTableReport
