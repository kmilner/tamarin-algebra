import TamarinAlgebra.Rewrite.Tables.ConstructorPresentation
import TamarinAlgebra.Wire.DHWireSymbols
import TamarinAlgebra.Rewrite.Tables.SubtermDecrease
import TamarinAlgebra.Wire.XorTableWire
import TamarinAlgebra.Theory.GroupTable
import TamarinAlgebra.Wire.BilinearTableWire
import TamarinAlgebra.Theory.UserAC
import TamarinAlgebra.Rewrite.Tables.SubtermTable

/-! Certify the decoded table in its full ambient signature. Symbol and variable
IDs may vary with the query. Matching a characteristic rule only proposes an
interpretation; the certificate checks the complete oriented rule table. -/
namespace TamarinAlgebra.CertifiedTable
open TotalUnifyWire Rewriting DHPeer MaudeOperations
variable {d : Dictionary}

private structure Tower (s : Signature) where
  pow : s.FreeSym
  mul : s.ACSym
  x : Variable
  y : Variable
  z : Variable

private def tower {s : Signature} [DecidableEq s.FreeSym] (r : Equation s) : Option (Tower s) := do
  let .free pow args := r.lhs | none
  let [.free inner pair,.var z] := List.ofFn args | none
  let [.var x,.var y] := List.ofFn pair | none
  let .free outer result := r.rhs | none
  let [.var base,.ac mul _ _] := List.ofFn result | none
  guard (inner == pow && outer == pow && base == x)
  return ⟨pow,mul,x,y,z⟩

private def unit {s : Signature} [DecidableEq s.FreeSym] (pow : s.FreeSym) (r : Equation s) : Option s.FreeSym := do
  let .free f args := r.lhs | none
  let [.var x,.free one _] := List.ofFn args | none
  let .var v := r.rhs | none
  guard (f == pow && x == v && s.arity one == 0)
  return one

private def neutral {s : Signature} [DecidableEq s.FreeSym] (pow : s.FreeSym) (r : Equation s) : Option s.FreeSym := do
  let .free f args := r.lhs | none
  let [.free n _,.var _] := List.ofFn args | none
  let .free rhs _ := r.rhs | none
  guard (f == pow && n == rhs && s.arity n == 0)
  return n

private def inverse {s : Signature} [DecidableEq s.FreeSym] (r : Equation s) : Option s.FreeSym := do
  let .free f args := r.lhs | none
  let [.free g xs] := List.ofFn args | none
  let [.var x] := List.ofFn xs | none
  let .var rhs := r.rhs | none
  guard (f == g && x == rhs)
  return f

private def detect (rs : Problem d.sig) : Option (Symbols d.sig × (Fin 3 → Variable)) := do
  let t ← rs.findSome? (tower (s := d.sig))
  let o ← rs.findSome? (unit t.pow)
  let n ← rs.findSome? (neutral t.pow)
  let i ← rs.findSome? (inverse (s := d.sig))
  let decl ← DHWire.readSymbols t.pow i o n t.mul
  return (decl,fun k => match k with | 0 => t.x | 1 => t.y | 2 => t.z)

private def components (xs : List (XorTable.Schema d.sig)) (units : List (UserAC.Schema d.sig)) :
    List (PresentationComponents.Independent (TableAmbient.sig d)) :=
  (xs.map fun x =>
    let a := XorTable.liftSchema x
    ⟨GroupPresentationParts.xorPart a,fun inv apps => GroupPresentationParts.xorLocal a inv apps⟩) ++
  units.map fun u =>
    let a := UserAC.liftSchema u
    ⟨a.part,a.localProof⟩

private def dh (rs : Problem d.sig) (fuel : Nat) (s : Symbols d.sig)
    (ks : Fin 3 → Variable) (xs : List (XorTable.Schema d.sig))
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Bool :=
  let ambient := TableAmbient.liftRules rs
  let dh := DHWire.liftSymbols s
  let extensions := parts.map (GroupTable.independent dh) ++
    (BilinearTable.detect s rs).map (fun b => GroupTable.bilinear dh (BilinearTable.liftSchema b))
  let base : Head (TableAmbient.sig d) → Nat
    | .ac (.inl f) => if xs.any (fun a => a.f == f) then 2 else 1
    | h => ExactTable.weight h
  let weights := fun (whole : Problem (TableAmbient.sig d)) =>
    let inferred := SubtermDecrease.proposeWeight (fun _ => 1) whole
    if SymbolWeight.decreasing inferred whole then inferred else SubtermDecrease.proposeWeight base whole
  decide (∀ i, (ks i).sort = .msg) && decide (∀ i j, ks i = ks j → i = j) &&
    GroupTable.accepts dh ks extensions weights fuel ambient

private def withoutDH (rs : Problem (TableAmbient.sig d)) (fuel : Nat)
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Bool :=
  PresentationComponents.accepts (parts.map PresentationComponents.Independent.toPart)
    (SubtermDecrease.proposeWeight (fun _ => 1)) fuel rs

/-! The compiled certifier runs `dh` and `withoutDH` as the definitions below:
each proposed weighting is chosen once, as data (`SubtermDecrease.propose`), and
every weight lookup reads that choice. -/

private def dhProposed (rs : Problem d.sig) (fuel : Nat) (s : Symbols d.sig)
    (ks : Fin 3 → Variable) (xs : List (XorTable.Schema d.sig))
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Bool :=
  let ambient := TableAmbient.liftRules rs
  let dh := DHWire.liftSymbols s
  let extensions := parts.map (GroupTable.independent dh) ++
    (BilinearTable.detect s rs).map (fun b => GroupTable.bilinear dh (BilinearTable.liftSchema b))
  let base : Head (TableAmbient.sig d) → Nat
    | .ac (.inl f) => if xs.any (fun a => a.f == f) then 2 else 1
    | h => ExactTable.weight h
  let one : Head (TableAmbient.sig d) → Nat := fun _ => 1
  let whole := PresentationComponents.table
    (GroupPresentationParts.dhPart dh ks :: extensions.map GroupTable.Extension.toPart) ambient
  let inferred := (SubtermDecrease.propose one whole).weight one
  let weight := if SymbolWeight.decreasing inferred whole then inferred
    else (SubtermDecrease.propose base whole).weight base
  decide (∀ i, (ks i).sort = .msg) && decide (∀ i j, ks i = ks j → i = j) &&
    GroupTable.accepts dh ks extensions (fun _ => weight) fuel ambient

@[csimp] private theorem dh_eq_proposed : @dh = @dhProposed := by
  funext d rs fuel s ks xs parts
  simp only [dh,dhProposed,GroupTable.accepts]
  conv => lhs; rw [PresentationComponents.accepts_table_weights (s := TableAmbient.sig d)]
  simp only [SubtermDecrease.propose_weight]

private def withoutDHProposed (rs : Problem (TableAmbient.sig d)) (fuel : Nat)
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Bool :=
  let ps := parts.map PresentationComponents.Independent.toPart
  let one : Head (TableAmbient.sig d) → Nat := fun _ => 1
  let weight := (SubtermDecrease.propose one (PresentationComponents.table ps rs)).weight one
  PresentationComponents.accepts ps (fun _ => weight) fuel rs

@[csimp] private theorem withoutDH_eq_proposed : @withoutDH = @withoutDHProposed := by
  funext d rs fuel parts
  simp only [withoutDH,withoutDHProposed]
  conv => lhs; rw [PresentationComponents.accepts_table_weights (s := TableAmbient.sig d)]
  simp only [SubtermDecrease.propose_weight]

/-- The work units of the counter the row check of each strategy receives at
a budget: 2048 for each unit of the budget. On the user equations of the
Tamarin corpus, the budgets 4, 16 and 384 of the Rust prover give several
times the work that every table accepted at that budget before the counter
was introduced needs. -/
def counter (budget : Nat) : Nat := budget * 2048

/-- Whether the certifier accepts the table at a budget: the DH presentation,
when the rules contain the DH rules, or the presentation without DH passes,
the row check of each running in its own counter of `counter fuel` units. -/
def admits (rs : Problem d.sig) (fuel : Nat) : Bool :=
  let ambient := TableAmbient.liftRules rs
  if rs.any (fun r => match r.lhs with | .ac .. => true | _ => false) then
    let xs := XorTable.candidates rs
    let parts := components xs (UserAC.candidates rs)
    (detect rs).any (fun (s,ks) => dh rs (counter fuel) s ks xs parts) || withoutDH ambient (counter fuel) parts
  else withoutDH ambient (counter fuel) []

theorem admits_sound {rs : Problem d.sig} {fuel} (ok : admits rs fuel) :
    ReferenceReduction.Bound (TableAmbient.liftRules rs) ∧ CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) ∧
      FiniteVariantProperty (ruleRoot (TableAmbient.liftRules rs)) := by
  unfold admits at ok
  dsimp only at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with dhOK | otherOK
    · obtain ⟨⟨s,ks⟩,_,found⟩ := (Option.any_eq_true _ _).mp dhOK
      simp only [dh,Bool.and_eq_true,decide_eq_true_eq] at found
      obtain ⟨⟨typed,distinct⟩,accepted⟩ := found
      exact GroupTable.accepts_sound typed distinct accepted
    · exact PresentationComponents.independent_complete otherOK
  · exact PresentationComponents.independent_complete ok

/-- The certifier accepts every table of constructor-pattern rules whose
results are subterms or constants, at every depth. -/
theorem admits_subterm {rs : Problem d.sig} (cls : SubtermTable.Presentation rs) (fuel : Nat) :
    admits rs fuel = true := by
  have plain : rs.any (fun r => match r.lhs with | .ac .. => true | _ => false) = false := by
    apply List.any_eq_false.mpr
    intro r hr
    obtain ⟨f,xs,shape,_⟩ := cls.patterns r hr
    rw [shape]
    simp
  unfold admits
  simp only [plain]
  exact SubtermTable.accepted cls (counter fuel)

/-! The budget is spent only on rows that no component claims. A table that
`admits` accepts at budget zero through components that claim each of its rows
is therefore accepted at every budget. -/

private def claimsAll {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym]
    [DecidableEq s.ACSym] [DecidableEq s.Atom] (ps : List (PresentationComponents.Part s))
    (rs : Problem s) : Bool :=
  (PresentationComponents.table ps rs).all fun r => PresentationComponents.claimed ps (ConstructorVariants.head r.lhs)

private theorem accepts_budget {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym]
    [DecidableEq s.ACSym] [DecidableEq s.Atom] {ps : List (PresentationComponents.Part s)} {w a rs}
    (claims : claimsAll ps rs) (ok : PresentationComponents.accepts ps w a rs) (b : Nat) :
    PresentationComponents.accepts ps w b rs := by
  have owned := List.all_eq_true.mp claims
  unfold PresentationComponents.accepts at ok ⊢
  simp only [Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,Work.passes_of_always (PresentationComponents.rows_always owned) b⟩

private def dhBudgetFree (rs : Problem d.sig) (s : Symbols d.sig)
    (ks : Fin 3 → Variable) (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) :
    Bool :=
  let ambient := TableAmbient.liftRules rs
  let dh := DHWire.liftSymbols s
  let extensions := parts.map (GroupTable.independent dh) ++
    (BilinearTable.detect s rs).map (fun b => GroupTable.bilinear dh (BilinearTable.liftSchema b))
  claimsAll (GroupPresentationParts.dhPart dh ks :: extensions.map GroupTable.Extension.toPart) ambient

private theorem dh_budget {rs : Problem d.sig} {s ks xs parts}
    (free : dhBudgetFree rs s ks parts) (ok : dh rs 0 s ks xs parts) (fuel : Nat) :
    dh rs fuel s ks xs parts := by
  simp only [dh,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,accepts_budget free ok.2 fuel⟩

/-- Acceptance at budget zero by components that claim every row they check. -/
def budgetFree (rs : Problem d.sig) : Bool :=
  let ambient := TableAmbient.liftRules rs
  if rs.any (fun r => match r.lhs with | .ac .. => true | _ => false) then
    let xs := XorTable.candidates rs
    let parts := components xs (UserAC.candidates rs)
    (detect rs).any (fun (s,ks) => dh rs 0 s ks xs parts && dhBudgetFree rs s ks parts) ||
      (withoutDH ambient 0 parts &&
        claimsAll (parts.map PresentationComponents.Independent.toPart) ambient)
  else withoutDH ambient 0 [] && claimsAll [] ambient

theorem admits_of_budgetFree {rs : Problem d.sig} (ok : budgetFree rs) (fuel : Nat) :
    admits rs fuel = true := by
  unfold budgetFree at ok
  unfold admits
  split at ok
  · rename_i active
    simp only [active,ite_true]
    rcases Bool.or_eq_true_iff.mp ok with dhOK | otherOK
    · obtain ⟨⟨s,ks⟩,found,hit⟩ := (Option.any_eq_true _ _).mp dhOK
      obtain ⟨zero,free⟩ := Bool.and_eq_true_iff.mp hit
      exact Bool.or_eq_true_iff.mpr (.inl ((Option.any_eq_true _ _).mpr
        ⟨⟨s,ks⟩,found,dh_budget free zero (counter fuel)⟩))
    · obtain ⟨zero,free⟩ := Bool.and_eq_true_iff.mp otherOK
      exact Bool.or_eq_true_iff.mpr (.inr (accepts_budget free zero (counter fuel)))
  · rename_i plain
    simp only [plain]
    obtain ⟨zero,free⟩ := Bool.and_eq_true_iff.mp ok
    exact accepts_budget free zero (counter fuel)

/-! ## The strategies of `admits`

`admits` tries at most two presentations of the table, in this order: the DH
presentation, when the rules contain the DH tower (`detect`), and the
presentation by the components without DH. Each is a precondition and a call
of `PresentationComponents.accepts` with weights chosen from the table, and
`admits` accepts exactly when one of them passes (`admits_strategies`).
`CertifiedTableReport` reads a refusal through them. -/

/-- One presentation `admits` tries: `ready` and then
`PresentationComponents.accepts parts (fun _ => weight) fuel rows`. -/
structure Strategy (d : Dictionary) where
  /-- The DH presentation (`dh`), or the presentation without DH (`withoutDH`). -/
  dh : Bool
  /-- The precondition: the variables of the DH rules are messages and distinct. -/
  ready : Bool
  parts : List (PresentationComponents.Part (TableAmbient.sig d))
  weight : Head (TableAmbient.sig d) → Nat
  rows : Problem (TableAmbient.sig d)

private def dhStrategy (rs : Problem d.sig) (s : Symbols d.sig)
    (ks : Fin 3 → Variable) (xs : List (XorTable.Schema d.sig))
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Strategy d :=
  let ambient := TableAmbient.liftRules rs
  let dh := DHWire.liftSymbols s
  let extensions := parts.map (GroupTable.independent dh) ++
    (BilinearTable.detect s rs).map (fun b => GroupTable.bilinear dh (BilinearTable.liftSchema b))
  let base : Head (TableAmbient.sig d) → Nat
    | .ac (.inl f) => if xs.any (fun a => a.f == f) then 2 else 1
    | h => ExactTable.weight h
  let one : Head (TableAmbient.sig d) → Nat := fun _ => 1
  let ps := GroupPresentationParts.dhPart dh ks :: extensions.map GroupTable.Extension.toPart
  let whole := PresentationComponents.table ps ambient
  let inferred := (SubtermDecrease.propose one whole).weight one
  { dh := true
    ready := decide (∀ i, (ks i).sort = .msg) && decide (∀ i j, ks i = ks j → i = j)
    parts := ps
    weight := if SymbolWeight.decreasing inferred whole then inferred
      else (SubtermDecrease.propose base whole).weight base
    rows := ambient }

private def plainStrategy (rs : Problem (TableAmbient.sig d))
    (parts : List (PresentationComponents.Independent (TableAmbient.sig d))) : Strategy d :=
  let ps := parts.map PresentationComponents.Independent.toPart
  let one : Head (TableAmbient.sig d) → Nat := fun _ => 1
  { dh := false, ready := true, parts := ps
    weight := (SubtermDecrease.propose one (PresentationComponents.table ps rs)).weight one
    rows := rs }

/-- The presentations `admits` tries, in its order. -/
def strategies (rs : Problem d.sig) : List (Strategy d) :=
  let ambient := TableAmbient.liftRules rs
  if rs.any (fun r => match r.lhs with | .ac .. => true | _ => false) then
    let xs := XorTable.candidates rs
    let parts := components xs (UserAC.candidates rs)
    (detect rs).toList.map (fun (s,ks) => dhStrategy rs s ks xs parts) ++ [plainStrategy ambient parts]
  else [plainStrategy ambient []]

/-- What a strategy checks at a budget. -/
def Strategy.passes (st : Strategy d) (fuel : Nat) : Bool :=
  st.ready && PresentationComponents.accepts st.parts (fun _ => st.weight) (counter fuel) st.rows

theorem Strategy.passes_mono {st : Strategy d} {fuel fuel' : Nat} (ok : st.passes fuel) (le : fuel ≤ fuel') :
    st.passes fuel' := by
  simp only [Strategy.passes, Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,PresentationComponents.accepts_mono ok.2 (Nat.mul_le_mul_right _ le)⟩

theorem admits_strategies (rs : Problem d.sig) (fuel : Nat) :
    admits rs fuel = (strategies rs).any (·.passes fuel) := by
  have plain (rs : Problem (TableAmbient.sig d)) parts :
      withoutDH rs (counter fuel) parts = (plainStrategy rs parts).passes fuel := by
    rw [withoutDH_eq_proposed]
    rfl
  have viaDH s ks xs parts : dh rs (counter fuel) s ks xs parts = (dhStrategy rs s ks xs parts).passes fuel := by
    rw [dh_eq_proposed]
    rfl
  unfold admits strategies
  dsimp only
  split
  · cases detect rs with
    | none => simp only [Option.any_none, Bool.false_or, Option.toList_none, List.map_nil,
        List.nil_append, List.any_cons, List.any_nil, Bool.or_false, plain]
    | some p =>
      obtain ⟨s,ks⟩ := p
      simp only [Option.any_some, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.any_cons, List.any_nil, Bool.or_false, plain, viaDH]
  · simp only [List.any_cons, List.any_nil, Bool.or_false, plain]

/-- Acceptance is monotone in the budget: a table accepted at a budget is
accepted at every larger one. -/
theorem admits_mono {rs : Problem d.sig} {fuel fuel' : Nat} (ok : admits rs fuel) (le : fuel ≤ fuel') :
    admits rs fuel' := by
  rw [admits_strategies] at ok ⊢
  obtain ⟨st,mem,passes⟩ := List.any_eq_true.mp ok
  exact List.any_eq_true.mpr ⟨st,mem,Strategy.passes_mono passes le⟩

/-! ## The verdict

`verdict` is `admits` with three replies. It tries the strategies in the order
of `admits` and accepts exactly when `admits` does (`verdict_accepted`). When
no strategy passes, it tells a row check that ran out of its work counter
(`outOfBudget`) apart from a refusal that no budget changes (`rejected`,
`verdict_rejected_mono`): the checks other than the row check read no budget,
and a row check that ended with `false` ends so with every larger counter
(`Work.run_mono`). The verdict is read off the counter: it does not depend on
the explanation of `CertifiedTableReport` or on the refuter. -/

/-- The verdict of a row check run with the counter `n`: `accepted` or
`rejected` when it ends with `true` or `false`, `outOfBudget` when the counter
ran out. -/
def runVerdict {P : Prop} (m : Work {b : Bool // b = true → P}) (n : Nat) : CertifyVerdict :=
  match m.run n with
  | some (v,_) => if v.val then .accepted else .rejected
  | none => .outOfBudget

theorem runVerdict_accepted {P : Prop} (m : Work {b : Bool // b = true → P}) (n : Nat) :
    runVerdict m n = .accepted ↔ m.passes n = true := by
  unfold runVerdict Work.passes Work.eval
  cases h : m.run n with
  | none => simp
  | some p =>
    obtain ⟨⟨b,_⟩,k⟩ := p
    cases b <;> simp

theorem runVerdict_outOfBudget {P : Prop} (m : Work {b : Bool // b = true → P}) (n : Nat) :
    runVerdict m n = .outOfBudget ↔ m.run n = none := by
  unfold runVerdict
  cases h : m.run n with
  | none => simp
  | some p =>
    obtain ⟨⟨b,_⟩,k⟩ := p
    cases b <;> simp

theorem runVerdict_rejected_mono {P : Prop} {m : Work {b : Bool // b = true → P}} {n n' : Nat}
    (h : runVerdict m n = .rejected) (le : n ≤ n') : runVerdict m n' = .rejected := by
  unfold runVerdict at h ⊢
  cases ran : m.run n with
  | none => simp [ran] at h
  | some p =>
    obtain ⟨v,k⟩ := p
    rw [Work.run_mono ran le]
    simpa [ran] using h

/-- What a strategy gives at a budget: `accepted` when it passes
(`Strategy.passes`); `outOfBudget` when its precondition and the checks other
than the row check pass and the row check runs out of its counter of
`counter fuel` units; `rejected` otherwise. -/
def Strategy.verdict (st : Strategy d) (fuel : Nat) : CertifyVerdict :=
  let whole := PresentationComponents.table st.parts st.rows
  if st.ready && PresentationComponents.shaped st.parts st.rows whole st.weight then
    runVerdict (PresentationComponents.rows st.parts whole st.weight) (counter fuel)
  else .rejected

theorem Strategy.verdict_accepted (st : Strategy d) (fuel : Nat) :
    st.verdict fuel = .accepted ↔ st.passes fuel = true := by
  unfold Strategy.verdict Strategy.passes
  rw [PresentationComponents.accepts_shaped (s := TableAmbient.sig d)]
  dsimp only
  cases st.ready <;>
    cases PresentationComponents.shaped st.parts st.rows (PresentationComponents.table st.parts st.rows) st.weight <;>
    simp [runVerdict_accepted]

theorem Strategy.verdict_outOfBudget (st : Strategy d) (fuel : Nat) :
    st.verdict fuel = .outOfBudget ↔ st.ready = true ∧
      PresentationComponents.shaped st.parts st.rows (PresentationComponents.table st.parts st.rows) st.weight =
        true ∧
      (PresentationComponents.rows st.parts (PresentationComponents.table st.parts st.rows) st.weight).run
        (counter fuel) = none := by
  unfold Strategy.verdict
  dsimp only
  cases st.ready <;>
    cases PresentationComponents.shaped st.parts st.rows (PresentationComponents.table st.parts st.rows) st.weight <;>
    simp [runVerdict_outOfBudget]

theorem Strategy.verdict_rejected_mono {st : Strategy d} {fuel fuel' : Nat} (h : st.verdict fuel = .rejected)
    (le : fuel ≤ fuel') : st.verdict fuel' = .rejected := by
  unfold Strategy.verdict at h ⊢
  dsimp only at h ⊢
  split
  · rename_i ready
    simp only [ready, ite_true] at h
    exact runVerdict_rejected_mono h (Nat.mul_le_mul_right _ le)
  · rfl

/-- `a`, or else `b ()`: `accepted` when one of them is, otherwise
`outOfBudget` when one of them is, otherwise `rejected`. `b` runs only when
`a` is not `accepted`. -/
def either (a : CertifyVerdict) (b : Unit → CertifyVerdict) : CertifyVerdict :=
  match a with
  | .accepted => .accepted
  | .rejected => b ()
  | .outOfBudget =>
    match b () with
    | .accepted => .accepted
    | _ => .outOfBudget

theorem either_rejected (a : CertifyVerdict) : either a (fun _ => .rejected) = a := by
  cases a <;> rfl

/-- The verdicts of strategies tried in order, by `either`. -/
def first : List CertifyVerdict → CertifyVerdict
  | [] => .rejected
  | v :: vs => either v fun _ => first vs

theorem first_eq (vs : List CertifyVerdict) :
    first vs = if .accepted ∈ vs then .accepted else if .outOfBudget ∈ vs then .outOfBudget else .rejected := by
  induction vs with
  | nil => simp [first]
  | cons v vs ih =>
    simp only [first]
    rw [ih]
    by_cases a : CertifyVerdict.accepted ∈ vs <;> by_cases o : CertifyVerdict.outOfBudget ∈ vs <;> cases v <;>
      simp [a, o, either]

/-- Whether the certifier accepts the table at a budget, with three replies:
`admits` (`verdict_accepted`), with a refusal told apart into `outOfBudget`,
when the row check of a strategy whose other checks pass ran out of its
counter, and `rejected` otherwise. -/
def verdict (rs : Problem d.sig) (fuel : Nat) : CertifyVerdict :=
  let ambient := TableAmbient.liftRules rs
  if rs.any (fun r => match r.lhs with | .ac .. => true | _ => false) then
    let xs := XorTable.candidates rs
    let parts := components xs (UserAC.candidates rs)
    either ((detect rs).elim .rejected fun (s,ks) => (dhStrategy rs s ks xs parts).verdict fuel)
      fun _ => (plainStrategy ambient parts).verdict fuel
  else (plainStrategy ambient []).verdict fuel

theorem verdict_strategies (rs : Problem d.sig) (fuel : Nat) :
    verdict rs fuel = first ((strategies rs).map (·.verdict fuel)) := by
  unfold verdict strategies
  dsimp only
  split
  · cases detect rs with
    | none =>
      simp only [Option.elim_none, Option.toList_none, List.map_nil, List.nil_append,
        List.map_cons, first, either_rejected]
      rfl
    | some p =>
      obtain ⟨s,ks⟩ := p
      simp only [Option.elim_some, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, first, either_rejected]
  · simp only [List.map_cons, List.map_nil, first, either_rejected]

theorem verdict_accepted (rs : Problem d.sig) (fuel : Nat) :
    verdict rs fuel = .accepted ↔ admits rs fuel = true := by
  rw [verdict_strategies, admits_strategies, first_eq, List.any_eq_true]
  simp only [List.mem_map]
  constructor
  · intro h
    split at h
    · rename_i found
      obtain ⟨st,mem,accepted⟩ := found
      exact ⟨st,mem,(Strategy.verdict_accepted st fuel).mp accepted⟩
    · split at h <;> cases h
  · rintro ⟨st,mem,passes⟩
    rw [ite_eq_left ⟨st,mem,(Strategy.verdict_accepted st fuel).mpr passes⟩]

/-- A rejection holds at every larger budget. -/
theorem verdict_rejected_mono {rs : Problem d.sig} {fuel fuel' : Nat} (h : verdict rs fuel = .rejected)
    (le : fuel ≤ fuel') : verdict rs fuel' = .rejected := by
  rw [verdict_strategies, first_eq] at h ⊢
  have every : ∀ st ∈ strategies rs, st.verdict fuel = .rejected := by
    simp only [List.mem_map] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i noAccepted noOut
        intro st mem
        cases v : st.verdict fuel
        · rfl
        · exact absurd ⟨st,mem,v⟩ noAccepted
        · exact absurd ⟨st,mem,v⟩ noOut
  have later : ∀ st ∈ strategies rs, st.verdict fuel' = .rejected :=
    fun st mem => Strategy.verdict_rejected_mono (every st mem) le
  simp only [List.mem_map]
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨st,mem,out⟩
    rw [later st mem] at out
    cases out
  · rintro ⟨st,mem,yes⟩
    rw [later st mem] at yes
    cases yes

/-- A table rejected at a budget is accepted at no budget. -/
theorem verdict_rejected {rs : Problem d.sig} {fuel : Nat} (h : verdict rs fuel = .rejected) (fuel' : Nat) :
    verdict rs fuel' ≠ .accepted := by
  intro accepted
  rcases Nat.le_total fuel fuel' with le | le
  · rw [verdict_rejected_mono h le] at accepted
    cases accepted
  · have := (verdict_accepted rs fuel).mpr (admits_mono ((verdict_accepted rs fuel').mp accepted) le)
    rw [h] at this
    cases this

end TamarinAlgebra.CertifiedTable
