import TamarinAlgebra.Rewrite.Tables.CertifiedTable
import TamarinAlgebra.Rewrite.Tables.RefutedTable

/-! Why `CertifiedTable.verdict` refuses a table: a second traversal of the
checks of each strategy of the certifier (`CertifiedTable.strategies`), which
names the first check that fails and the row it fails on. It is advice, tied
to the certifier by its verdict: the verdict of the explanation is the
certifier's (`explain_verdict`), so it reports acceptance exactly when the
certifier accepts (`explain_accepted`), a refusal it calls independent of the
budget is one at every budget (`explain_rejected`), and a refusal it calls out
of budget is one where the work counter of a row check ran out
(`explain_outOfBudget`).

The checks of `PresentationComponents.accepts` other than the row check read
no budget, and so a failure of one of them is a failure at every budget. The
row check runs in a work counter (`Work`): it ends with a verdict, or it runs
out. A verdict does not depend on the counter (`Work.run_mono`), so a row
check that ended with `false` fails at every budget, and one that ran out is
reported as out of budget. A row check that ended with `false` is reported as
a failure of confluence when the refuter of `RefutedTable` finds two normal
forms of a left side, which no budget can certify. A row check that ran out
carries what the refuter finds as a hint (`explain_outOfBudget_hint`): the
table is not a canonical presentation, so no budget will certify it
(`refuted_sound`). The refuter changes only which check a rejection names and
the hint of an out-of-budget outcome, never the verdict. -/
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
  result, constructor overlap) and the search for the variants of the left
  side did not close. The ground-result test, the overlap test and the search
  spend the work counter of the budget. A row check that ran out of work is
  reported out of budget; one that ended fails at every budget: for instance,
  two rows of the closed set of variants give different irreducible values on
  a common instance of their inputs. -/
  | rowCheck
  /-- The left side of a rule has two irreducible reducts that differ modulo
  the C and AC laws (found by the search of `tamarin_theory_refute` within the
  budget): the rules are not confluent, and no budget certifies them. -/
  | confluence
  /-- The table of the theory does not decode. -/
  | decoding
  deriving DecidableEq, Repr, Inhabited

/-- A failed check: which, the row of the table it failed on when it is about
one row, and whether the work counter ran out. -/
structure Failure (s : Signature) where
  check : Check
  row : Option (Equation s)
  exhausted : Bool

/-- What `explain` reports on a table. -/
inductive Outcome (s : Signature) where
  | accepted
  /-- The work counter of a row check ran out; a larger budget may pass it,
  or may not. `hint` is what the refuter finds (`refuted`), when it finds
  something: a failure of `confluence`, which shows that no budget passes the
  table. It does not change the verdict. -/
  | outOfBudget (f : Failure s) (hint : Option (Failure s))
  /-- No budget passes the table. -/
  | rejected (f : Failure s)

/-- The certifier's verdict an outcome reports. -/
def Outcome.verdict {s : Signature} : Outcome s → CertifyVerdict
  | .accepted => .accepted
  | .outOfBudget .. => .outOfBudget
  | .rejected _ => .rejected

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
      (fixedChecks ps w rs &&
        (PresentationComponents.rows ps (PresentationComponents.table ps rs) w).passes fuel) := by
  have unfolded : PresentationComponents.accepts ps (fun _ => w) fuel rs =
      let whole := PresentationComponents.table ps rs
      (whole.all (shapeOK ps) && (ps.isEmpty || (rs.all (present whole) && whole.all (present rs))) &&
        ps.all (fun p => whole.all (ownRow p)) && TableDecrease.sorted whole &&
        SymbolWeight.decreasing w whole && (PresentationComponents.rows ps whole w).passes fuel) := rfl
  rw [unfolded]
  dsimp only [fixedChecks]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, SymbolWeight.decreasing, List.all_eq_true, lighter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, dec⟩, rows⟩
    exact ⟨⟨⟨⟨⟨⟨shape, fun r hr => (dec r hr).2⟩, sorted⟩, agree⟩, own⟩, fun r hr => (dec r hr).1⟩, rows⟩
  · rintro ⟨⟨⟨⟨⟨⟨shape, dup⟩, sorted⟩, agree⟩, own⟩, light⟩, rows⟩
    exact ⟨⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, fun r hr => ⟨light r hr, dup r hr⟩⟩, rows⟩

/-- `fixedChecks` is `PresentationComponents.shaped`, the checks the certifier
runs before the row check, in another order. -/
theorem shaped_eq (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (rs : Problem s) :
    PresentationComponents.shaped ps rs (PresentationComponents.table ps rs) w = fixedChecks ps w rs := by
  have unfolded : PresentationComponents.shaped ps rs (PresentationComponents.table ps rs) w =
      let whole := PresentationComponents.table ps rs
      (whole.all (shapeOK ps) && (ps.isEmpty || (rs.all (present whole) && whole.all (present rs))) &&
        ps.all (fun p => whole.all (ownRow p)) && TableDecrease.sorted whole &&
        SymbolWeight.decreasing w whole) := rfl
  rw [unfolded]
  dsimp only [fixedChecks]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, SymbolWeight.decreasing, List.all_eq_true, lighter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, dec⟩
    exact ⟨⟨⟨⟨⟨shape, fun r hr => (dec r hr).2⟩, sorted⟩, agree⟩, own⟩, fun r hr => (dec r hr).1⟩
  · rintro ⟨⟨⟨⟨⟨shape, dup⟩, sorted⟩, agree⟩, own⟩, light⟩
    exact ⟨⟨⟨⟨shape, agree⟩, own⟩, sorted⟩, fun r hr => ⟨light r hr, dup r hr⟩⟩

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

/-- The row on which the row check stopped with the counter `n`: the first row
no component claims whose check ended with `false` or ran out of work. Advice:
nothing is proved of it. -/
def stoppedRow (ps : List (PresentationComponents.Part s)) (whole : Problem s) (w : Head s → Nat) :
    List (Equation s) → Nat → Option (Equation s)
  | [], _ => none
  | r :: rest, n =>
    if PresentationComponents.claimed ps (head r.lhs) then stoppedRow ps whole w rest n
    else match (PresentationComponents.checkOther whole w r).run n with
      | some (⟨true, _⟩, k) => stoppedRow ps whole w rest k
      | _ => some r

/-- The first check of `PresentationComponents.accepts` that fails with the
counter `fuel`: a check of `fixedChecks`, or the row check, which either ended
with `false` or ran out of work (`exhausted`). -/
def acceptsFailure (ps : List (PresentationComponents.Part s)) (w : Head s → Nat) (fuel : Nat)
    (rs : Problem s) : Option (Failure s) :=
  let whole := PresentationComponents.table ps rs
  first (fixedFailure ps w rs) fun _ =>
    match (PresentationComponents.rows ps whole w).run fuel with
    | none => some ⟨.rowCheck, stoppedRow ps whole w whole fuel, true⟩
    | some (v, _) => if v.val then none else some ⟨.rowCheck, stoppedRow ps whole w whole fuel, false⟩

theorem acceptsFailure_none {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} :
    acceptsFailure ps w fuel rs = none ↔ PresentationComponents.accepts ps (fun _ => w) fuel rs = true := by
  rw [accepts_split]
  simp only [acceptsFailure, first_none, fixedFailure_none, Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [Work.passes, Work.eval]
  split
  · rename_i none_
    simp [none_]
  · rename_i v k some_
    simp only [some_, Option.map_some]
    cases v.val <;> simp

/-- A failure that is not an exhausted counter is a failure at every budget. -/
theorem acceptsFailure_fixed {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} {f : Failure s} (h : acceptsFailure ps w fuel rs = some f) (fixed : f.exhausted = false)
    (fuel' : Nat) : PresentationComponents.accepts ps (fun _ => w) fuel' rs = false := by
  cases hf : fixedFailure ps w rs with
  | some _ =>
    have stuck : fixedChecks ps w rs = false :=
      Bool.eq_false_iff.mpr fun ok => by simp [fixedFailure_none.mpr ok] at hf
    rw [accepts_split, stuck, Bool.false_and]
  | none =>
    simp only [acceptsFailure, hf, first] at h
    split at h
    · cases h; cases fixed
    · rename_i v k ran
      split at h
      · cases h
      · rename_i failed
        rw [accepts_split, Bool.and_eq_false_iff]
        right
        apply Bool.eq_false_iff.mpr
        intro passes
        rcases Nat.le_total fuel fuel' with le | le
        · have later := Work.run_mono ran le
          simp [Work.passes, Work.eval, later, failed] at passes
        · have earlier := Work.passes_mono passes le
          simp [Work.passes, Work.eval, ran, failed] at earlier

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem first_some {α : Type} {a : Option α} {b : Unit → Option α} {x : α} (h : first a b = some x) :
    a = some x ∨ b () = some x := by
  cases a <;> simp_all [first]

private theorem fixedFailure_exhausted {ps : List (PresentationComponents.Part s)} {w : Head s → Nat}
    {rs : Problem s} {f : Failure s} (h : fixedFailure ps w rs = some f) : f.exhausted = false := by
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

/-- A failure reported as an exhausted counter is the row check, and it ran
out of work: with the counter `fuel` it gives no verdict. -/
theorem acceptsFailure_exhausted {ps : List (PresentationComponents.Part s)} {w : Head s → Nat} {fuel : Nat}
    {rs : Problem s} {f : Failure s} (h : acceptsFailure ps w fuel rs = some f) (out : f.exhausted = true) :
    f.check = .rowCheck ∧ fixedChecks ps w rs = true ∧
      (PresentationComponents.rows ps (PresentationComponents.table ps rs) w).run fuel = none := by
  cases hf : fixedFailure ps w rs with
  | some g =>
    simp only [acceptsFailure, hf, first] at h
    cases h
    rw [fixedFailure_exhausted hf] at out
    cases out
  | none =>
    simp only [acceptsFailure, hf, first] at h
    split at h
    · rename_i ran
      cases h
      exact ⟨rfl, fixedFailure_none.mp hf, ran⟩
    · split at h
      · cases h
      · cases h; cases out

/-! ### The strategies -/

variable {d : TotalUnifyWire.Dictionary}

/-- The first check of a strategy that fails at the budget. -/
def strategyFailure (st : CertifiedTable.Strategy d) (fuel : Nat) : Option (Failure (TableAmbient.sig d)) :=
  if st.ready then acceptsFailure st.parts st.weight (CertifiedTable.counter fuel) st.rows
  else some ⟨.dhVariables, none, false⟩

/-- The row check of the strategy ran out of work at the budget: the other
checks of the strategy pass, and its row check gives no verdict within the
counter `CertifiedTable.counter fuel`. -/
def Exhausted (st : CertifiedTable.Strategy d) (fuel : Nat) : Prop :=
  st.ready = true ∧ fixedChecks st.parts st.weight st.rows = true ∧
    (PresentationComponents.rows st.parts (PresentationComponents.table st.parts st.rows) st.weight).run
      (CertifiedTable.counter fuel) = none

theorem strategyFailure_none {st : CertifiedTable.Strategy d} {fuel : Nat} :
    strategyFailure st fuel = none ↔ st.passes fuel = true := by
  unfold strategyFailure CertifiedTable.Strategy.passes
  cases st.ready <;> simp [acceptsFailure_none]

theorem strategyFailure_fixed {st : CertifiedTable.Strategy d} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : strategyFailure st fuel = some f) (fixed : f.exhausted = false) (fuel' : Nat) :
    st.passes fuel' = false := by
  unfold strategyFailure at h
  unfold CertifiedTable.Strategy.passes
  cases ready : st.ready
  · rfl
  · simp only [ready, ite_true] at h
    simp only [Bool.true_and]
    exact acceptsFailure_fixed h fixed (CertifiedTable.counter fuel')

theorem strategyFailure_exhausted {st : CertifiedTable.Strategy d} {fuel : Nat}
    {f : Failure (TableAmbient.sig d)} (h : strategyFailure st fuel = some f) (out : f.exhausted = true) :
    f.check = .rowCheck ∧ Exhausted st fuel := by
  unfold strategyFailure at h
  split at h
  · rename_i ready
    obtain ⟨check, fixed, ran⟩ := acceptsFailure_exhausted h out
    exact ⟨check, ready, fixed, ran⟩
  · cases h
    cases out

/-- The verdict of a strategy is read off its first failure: none when it
passes, an exhausted counter when it is out of budget. -/
theorem strategyFailure_verdict (st : CertifiedTable.Strategy d) (fuel : Nat) :
    st.verdict fuel = match strategyFailure st fuel with
      | none => .accepted
      | some f => if f.exhausted then .outOfBudget else .rejected := by
  unfold CertifiedTable.Strategy.verdict strategyFailure
  dsimp only
  cases st.ready
  · simp
  · simp only [Bool.true_and, shaped_eq (s := TableAmbient.sig d)]
    unfold acceptsFailure
    dsimp only
    cases hf : fixedFailure st.parts st.weight st.rows with
    | some g =>
      have stuck : fixedChecks st.parts st.weight st.rows = false :=
        Bool.eq_false_iff.mpr fun ok => by simp [(fixedFailure_none (s := TableAmbient.sig d)).mpr ok] at hf
      simp [stuck, first, fixedFailure_exhausted hf]
    | none =>
      simp only [(fixedFailure_none (s := TableAmbient.sig d)).mp hf, ite_true, first,
        CertifiedTable.runVerdict]
      generalize (PresentationComponents.rows st.parts (PresentationComponents.table st.parts st.rows)
        st.weight).run (CertifiedTable.counter fuel) = ran
      rcases ran with _ | ⟨⟨b, _⟩, k⟩
      · rfl
      · cases b <;> rfl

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

/-- What the refuter, with allowance `fuel`, finds on the rules of the table:
a failure of check `confluence` on a rule whose left side has two normal
forms. -/
def refuted (rs : Problem d.sig) (fuel : Nat) : Option (Failure (TableAmbient.sig d)) :=
  (refutation (TableAmbient.liftRules rs) fuel).map fun r => ⟨.confluence, some r, false⟩

/-- A finding of the refuter is a failure of `confluence`, and the rules of the
table are not a canonical presentation (`RefutedTable.refutes_sound`), so no
budget certifies the table. -/
theorem refuted_sound {rs : Problem d.sig} {fuel : Nat} {g : Failure (TableAmbient.sig d)}
    (h : refuted rs fuel = some g) :
    g.check = .confluence ∧ ¬ MaudeOperations.CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) := by
  unfold refuted at h
  cases hr : refutation (TableAmbient.liftRules rs) fuel with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨by rw [← h], RefutedTable.refutes_sound (refutation_refutes hr)⟩

/-! ### The table -/

/-- What the certifier makes of the table at the budget: accepted when a
strategy passes. Otherwise, when the row check of a strategy ran out of work,
`outOfBudget` with the failure of the first such strategy, and with what the
refuter, with the budget as its allowance, finds (`refuted`) as a hint. When
every strategy failed a check with a verdict, which no budget changes,
`rejected` with the failure of the first strategy (the DH presentation when the
rules contain DH, which is the one meant for them); when that failure is the
row check and the refuter finds a rule with two normal forms, `rejected` with
check `confluence` instead. -/
def explain (rs : Problem d.sig) (fuel : Nat) : Outcome (TableAmbient.sig d) :=
  let fs := (CertifiedTable.strategies rs).map (strategyFailure · fuel)
  if fs.any (·.isNone) then .accepted
  else
    let failures := fs.filterMap id
    match failures.find? (·.exhausted) with
    | some f => .outOfBudget f (refuted rs fuel)
    | none =>
      match failures with
      | f :: _ =>
        if f.check = .rowCheck then
          match refuted rs fuel with
          | some g => .rejected g
          | none => .rejected f
        else .rejected f
      -- `strategies` is never empty.
      | [] => .rejected ⟨.ruleShape, none, false⟩

/-- The explanation reports the certifier's verdict. -/
theorem explain_verdict (rs : Problem d.sig) (fuel : Nat) :
    (explain rs fuel).verdict = CertifiedTable.verdict rs fuel := by
  rw [CertifiedTable.verdict_strategies, CertifiedTable.first_eq]
  have accepted (st : CertifiedTable.Strategy d) :
      st.verdict fuel = .accepted ↔ strategyFailure st fuel = none := by
    rw [strategyFailure_verdict]
    cases strategyFailure st fuel with
    | none => simp
    | some f => cases e : f.exhausted <;> simp [e]
  have out (st : CertifiedTable.Strategy d) :
      st.verdict fuel = .outOfBudget ↔ ∃ f, strategyFailure st fuel = some f ∧ f.exhausted = true := by
    rw [strategyFailure_verdict]
    cases strategyFailure st fuel with
    | none => simp
    | some f => cases e : f.exhausted <;> simp [e]
  unfold explain
  dsimp only
  simp only [List.mem_map]
  split
  · rename_i some_passes
    obtain ⟨o, mem, none_⟩ := List.any_eq_true.mp some_passes
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp mem
    rw [ite_eq_left ⟨st, hst, (accepted st).mpr (by simpa using none_)⟩]
    rfl
  · rename_i none_passes
    rw [ite_eq_right]
    · split
      · rename_i f found
        have exhausted : f.exhausted = true := by simpa using List.find?_some found
        obtain ⟨o, mem, hg⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp mem
        rw [ite_eq_left ⟨st, hst, (out st).mpr ⟨f, hg, exhausted⟩⟩]
        rfl
      · rename_i none_exhausted
        rw [ite_eq_right]
        · split
          · split
            · split <;> rfl
            · rfl
          · rfl
        · rintro ⟨st, hst, oob⟩
          obtain ⟨f, hf, exhausted⟩ := (out st).mp oob
          have := List.find?_eq_none.mp none_exhausted f
            (List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem hst, hf⟩)
          simp [exhausted] at this
    · rintro ⟨st, hst, yes⟩
      apply none_passes
      exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hst, by simp [(accepted st).mp yes]⟩

theorem explain_accepted (rs : Problem d.sig) (fuel : Nat) :
    explain rs fuel = .accepted ↔ CertifiedTable.admits rs fuel = true := by
  rw [← CertifiedTable.verdict_accepted, ← explain_verdict]
  cases explain rs fuel <;> simp [Outcome.verdict]

theorem explain_rejected {rs : Problem d.sig} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    (h : explain rs fuel = .rejected f) (fuel' : Nat) : CertifiedTable.admits rs fuel' = false := by
  have rejected : CertifiedTable.verdict rs fuel = .rejected := by
    rw [← explain_verdict, h]
    rfl
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact CertifiedTable.verdict_rejected rejected fuel' ((CertifiedTable.verdict_accepted rs fuel').mpr accepted)

/-- An `outOfBudget` explanation: the certifier refuses the table at this
budget, and the row check of some strategy ran out of work (`Exhausted`). -/
theorem explain_outOfBudget {rs : Problem d.sig} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    {hint : Option (Failure (TableAmbient.sig d))} (h : explain rs fuel = .outOfBudget f hint) :
    CertifiedTable.admits rs fuel = false ∧ f.check = .rowCheck ∧
      ∃ st ∈ CertifiedTable.strategies rs, strategyFailure st fuel = some f ∧ Exhausted st fuel := by
  have refused : CertifiedTable.admits rs fuel = false :=
    Bool.eq_false_iff.mpr fun ok => by simp [(explain_accepted rs fuel).mpr ok] at h
  unfold explain at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i g found
    cases h
    have out : f.exhausted = true := by simpa using List.find?_some found
    obtain ⟨o, mem, hg⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp mem
    obtain ⟨check, exhausted⟩ := strategyFailure_exhausted hg out
    exact ⟨refused, check, st, hst, hg, exhausted⟩
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h

/-- The hint of an `outOfBudget` explanation is what the refuter finds
(`refuted`), and so a present hint shows that no budget certifies the table
(`refuted_sound`). -/
theorem explain_outOfBudget_hint {rs : Problem d.sig} {fuel : Nat} {f : Failure (TableAmbient.sig d)}
    {hint : Option (Failure (TableAmbient.sig d))} (h : explain rs fuel = .outOfBudget f hint) :
    hint = refuted rs fuel := by
  unfold explain at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    rfl
  · split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h

/-- The index of a row of the ambient table among the rules of the table. -/
def ruleIndex (rs : Problem d.sig) (row : Equation (TableAmbient.sig d)) : Option Nat :=
  (TableAmbient.liftRules rs).findIdx? fun q => q.lhs == row.lhs && q.rhs == row.rhs

end TamarinAlgebra.CertifiedTableReport
