import TamarinAlgebra.Maude.Unify.MaudeUnifyAlgorithm
import TamarinAlgebra.Variants.Check.VariantFactoring
import Lean

/-! # Reference functions whose definitions changed since v0.2

Each definition below is the text of a reference function (a constant of
`BehaviourManifest.txt`) as it was at tag `v0.2`, under another name, followed
by a proof that it equals the function of the same name today for every
argument. The changes changed the kernel values of these functions, and so
their fingerprints in `BehaviourManifest.txt`, but not what they compute.

- `MaudeUnify.Dag.vars`, `eval`, `touched`, `inst` and `MaudeUnify.renameOut`
  gained `termination_by d => sizeOf d` (recursion on one natural number, which
  the kernel unfolds), and nothing else. The bodies are those of `v0.2`; `inst`
  calls today's `touched`, `mkComm` and `instArgs` (`instArgs` now merges with
  `KernelList.merge`, equal to `List.merge` by `KernelList.merge_eq`).
- `VariantCertificate.allJoined` finds the entry of a choice by its shapes
  alone; at `v0.2` it compared the codes of the shapes as well. The two agree on
  an index whose entries carry the codes of their shapes, and the index that
  `factored` builds does: `factored` with the `v0.2` `allJoined` is `factored`.

Run with `lake env lean Tests/ReferenceTermination.lean`; it fails if a proof
breaks or uses `sorry`. -/

namespace TamarinAlgebra.MaudeUnify.Dag
variable {s : Signature}

/-- `Dag.vars` at `v0.2`. -/
def varsV02 : Dag s → List Nat
  | .var i => [i]
  | .atom _ => []
  | .free _ args => args.attach.flatMap fun ⟨d, _⟩ => varsV02 d
  | .comm _ l r => varsV02 l ++ varsV02 r
  | .ac _ args => args.attach.flatMap fun ⟨d, _⟩ => varsV02 d

theorem varsV02_eq (d : Dag s) : varsV02 d = vars d := by
  induction d using induct' with
  | var i => simp [varsV02, vars]
  | atom a => simp [varsV02, vars]
  | free f args ih => rw [varsV02, vars]; congr 1; funext ⟨d, hd⟩; exact ih d hd
  | comm f l r il ir => rw [varsV02, vars, il, ir]
  | ac f args ih => rw [varsV02, vars]; congr 1; funext ⟨d, hd⟩; exact ih d hd

/-- `Dag.eval` at `v0.2`. -/
def evalV02 (ρ : Nat → Term s) : Dag s → Term s
  | .var i => ρ i
  | .atom a => .atom a
  | .free f args =>
    let ts := args.attach.map fun ⟨d, _⟩ => evalV02 ρ d
    .free f fun i => ts.getD i.val dflt
  | .comm f l r => .comm f (evalV02 ρ l) (evalV02 ρ r)
  | .ac f args =>
    match args.attach.map fun ⟨d, _⟩ => evalV02 ρ d with
    | [] => dflt
    | t :: ts => ACRepresentation.fold f t ts

theorem evalV02_eq (ρ : Nat → Term s) (d : Dag s) : evalV02 ρ d = eval ρ d := by
  induction d using induct' with
  | var i => rw [evalV02, eval]
  | atom a => rw [evalV02, eval]
  | free f args ih =>
    have same : (args.attach.map fun ⟨d, _⟩ => evalV02 ρ d) = args.attach.map fun ⟨d, _⟩ => eval ρ d := by
      congr 1; funext ⟨d, hd⟩; exact ih d hd
    rw [evalV02, eval]; dsimp only; rw [same]
  | comm f l r il ir => rw [evalV02, eval, il, ir]
  | ac f args ih =>
    have same : (args.attach.map fun ⟨d, _⟩ => evalV02 ρ d) = args.attach.map fun ⟨d, _⟩ => eval ρ d := by
      congr 1; funext ⟨d, hd⟩; exact ih d hd
    rw [evalV02, eval, same]
    rfl

end TamarinAlgebra.MaudeUnify.Dag

namespace TamarinAlgebra.MaudeUnify.Dag
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- `Dag.touched` at `v0.2`. -/
def touchedV02 (σ : Nat → Option (Dag s)) : Dag s → Bool
  | .var i => (σ i).isSome
  | .atom _ => false
  | .free _ args => args.attach.any fun ⟨d, _⟩ => touchedV02 σ d
  | .comm _ a b => touchedV02 σ a || touchedV02 σ b
  | .ac _ args => args.attach.any fun ⟨d, _⟩ => touchedV02 σ d

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem touchedV02_eq (σ : Nat → Option (Dag s)) (d : Dag s) : touchedV02 σ d = touched σ d := by
  induction d using induct' with
  | var i => rw [touchedV02, touched]
  | atom a => rw [touchedV02, touched]
  | free f args ih => rw [touchedV02, touched]; congr 1; funext ⟨d, hd⟩; exact ih d hd
  | comm f l r il ir => rw [touchedV02, touched, il, ir]
  | ac f args ih => rw [touchedV02, touched]; congr 1; funext ⟨d, hd⟩; exact ih d hd

/-- `Dag.inst` at `v0.2`. -/
def instV02 (r : Ranks s) (sortOf : Nat → Option SortId) (σ : Nat → Option (Dag s)) : Dag s → Dag s
  | .var i => (σ i).getD (.var i)
  | .atom a => .atom a
  | .free f args =>
    if touched σ (.free f args) then .free f (args.attach.map fun ⟨d, _⟩ => instV02 r sortOf σ d)
    else .free f args
  | .comm f a b =>
    if touched σ (.comm f a b) then mkComm r sortOf f (instV02 r sortOf σ a) (instV02 r sortOf σ b)
    else .comm f a b
  | .ac f args =>
    if touched σ (.ac f args) then
      .ac f (instArgs r sortOf f (args.attach.map fun ⟨d, _⟩ => (touched σ d, instV02 r sortOf σ d)))
    else .ac f args

theorem instV02_eq (r : Ranks s) (sortOf : Nat → Option SortId) (σ : Nat → Option (Dag s))
    (d : Dag s) : instV02 r sortOf σ d = inst r sortOf σ d := by
  induction d using induct' with
  | var i => rw [instV02, inst]
  | atom a => rw [instV02, inst]
  | free f args ih =>
    have same : (args.attach.map fun ⟨d, _⟩ => instV02 r sortOf σ d) =
        args.attach.map fun ⟨d, _⟩ => inst r sortOf σ d := by
      congr 1; funext ⟨d, hd⟩; exact ih d hd
    rw [instV02, inst, same]
  | comm f l r' il ir => rw [instV02, inst, il, ir]
  | ac f args ih =>
    have same : (args.attach.map fun ⟨d, _⟩ => (touched σ d, instV02 r sortOf σ d)) =
        args.attach.map fun ⟨d, _⟩ => (touched σ d, inst r sortOf σ d) := by
      congr 1; funext ⟨d, hd⟩; dsimp only; rw [ih d hd]
    rw [instV02, inst, same]

end TamarinAlgebra.MaudeUnify.Dag

namespace TamarinAlgebra.MaudeUnify
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- `renameOut` at `v0.2`. -/
def renameOutV02 (names : Array Nat) : Dag s → Dag s
  | .var i => .var (names.getD i 0)
  | .atom a => .atom a
  | .free f args => .free f (args.attach.map fun ⟨d, _⟩ => renameOutV02 names d)
  | .comm f a b => .comm f (renameOutV02 names a) (renameOutV02 names b)
  | .ac f args => .ac f (args.attach.map fun ⟨d, _⟩ => renameOutV02 names d)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem renameOutV02_eq (names : Array Nat) (d : Dag s) : renameOutV02 names d = renameOut names d := by
  induction d using Dag.induct' with
  | var i => rw [renameOutV02, renameOut]
  | atom a => rw [renameOutV02, renameOut]
  | free f args ih => rw [renameOutV02, renameOut]; congr 1; congr 1; funext ⟨d, hd⟩; exact ih d hd
  | comm f l r il ir => rw [renameOutV02, renameOut, il, ir]
  | ac f args ih => rw [renameOutV02, renameOut]; congr 1; congr 1; funext ⟨d, hd⟩; exact ih d hd

end TamarinAlgebra.MaudeUnify

namespace TamarinAlgebra.VariantCertificate
open Rewriting VariantJoin MaudeOperations ReferenceVariantFrontier TupleNarrowingFrontier
variable {s : Signature} {n : Nat}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
variable [Interrupt]

/-- `allJoined` at `v0.2`, which compared the codes of the shapes before the shapes. -/
def allJoinedV02 (index : Index s n) : List (Group s n) → List (Group s n × Point s n) → Bool
  | [], acc =>
    -- The caller is asked before every choice.
    Interrupt.guard false fun _ =>
      let wanted := acc.map fun e => shape e.1 e.2
      let number := codes wanted
      match index.find? fun e => e.1 == number && e.2.1 == wanted with
      | some e => joins e.2.2 acc [] []
      | none => false
  | g :: gs, acc => g.reps.all fun rep => allJoinedV02 index gs ((g,rep) :: acc)

/-- On an index whose entries carry the codes of their shapes, the `v0.2`
`allJoined` is today's. -/
theorem allJoinedV02_eq (index : Index s n) (coded : ∀ e ∈ index, e.1 = codes e.2.1) :
    ∀ (gs : List (Group s n)) (acc : List (Group s n × Point s n)),
      allJoinedV02 index gs acc = allJoined index gs acc
  | [], acc => by
    unfold allJoinedV02 allJoined
    dsimp only
    rw [find?_codes coded]
    rfl
  | g :: gs, acc => by
    unfold allJoinedV02 allJoined
    apply List.all_congr rfl
    intro rep
    exact allJoinedV02_eq index coded gs ((g,rep) :: acc)

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] [Interrupt] in
/-- The index of `factored` (the members with the shapes of their groups)
carries the codes of its shapes. -/
theorem factored_index_coded (groups : List (Group s n)) (members : List (Point s n)) :
    ∀ e ∈ (members.map fun m =>
      let shapes := groups.reverse.map fun g => shape g m
      (codes shapes,shapes,m) : Index s n), e.1 = codes e.2.1 := by
  intro e he
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  rfl

/-- `factored` at `v0.2`: its text, which calls the `v0.2` `allJoined`. -/
def factoredV02 (rules : List (Equation s)) (bound : ReferenceReduction.Bound rules)
    (vars : Normalized (ruleRoot rules) Substitution.identity) (query : Fin n → Term s)
    (fuel work : Nat) (members : List (Point s n)) : Bool :=
  let groups := resolve query members (split query (keysOf query) members)
  let index : Index s n := members.map fun m =>
    let shapes := groups.reverse.map fun g => shape g m
    (codes shapes,shapes,m)
  decide (1 < groups.length) &&
    (groups.all fun g => decide (g.reps.length < members.length)) &&
    ((List.finRange n).all fun i => groups.any fun g => g.slots.contains i) &&
    (groups.all fun g => accepted (saturated rules bound vars (restrict query g.slots) fuel work
      (g.reps.map (pick · g.slots)))) &&
    allJoinedV02 index groups []

theorem factoredV02_eq {rules : List (Equation s)} (bound : ReferenceReduction.Bound rules)
    (vars : Normalized (ruleRoot rules) Substitution.identity) (query : Fin n → Term s)
    (fuel work : Nat) (members : List (Point s n)) :
    factoredV02 rules bound vars query fuel work members = factored rules bound vars query fuel work members := by
  unfold factoredV02 factored
  dsimp only
  rw [allJoinedV02_eq _ (factored_index_coded _ members)]

end TamarinAlgebra.VariantCertificate

/-! No equality above rests on `sorry` or on an axiom beyond Lean's three. -/

open Lean in
run_cmd do
  let theorems := [``TamarinAlgebra.MaudeUnify.Dag.varsV02_eq, ``TamarinAlgebra.MaudeUnify.Dag.evalV02_eq,
    ``TamarinAlgebra.MaudeUnify.Dag.touchedV02_eq, ``TamarinAlgebra.MaudeUnify.Dag.instV02_eq,
    ``TamarinAlgebra.MaudeUnify.renameOutV02_eq, ``TamarinAlgebra.VariantCertificate.allJoinedV02_eq,
    ``TamarinAlgebra.VariantCertificate.factored_index_coded,
    ``TamarinAlgebra.VariantCertificate.factoredV02_eq]
  for t in theorems do
    let axioms ← Elab.Command.liftCoreM (collectAxioms t)
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{t} depends on {a}"
  logInfo m!"{theorems.length} equalities, on Lean's axioms only"
