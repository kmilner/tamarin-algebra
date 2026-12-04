import TamarinAlgebra.Maude.Unify.MaudeUnifyExport
import TamarinAlgebra.Maude.Unify.MaudeUnifySparse

/-!
# A faster reply for `tamarin_theory_maude_unify`

`MaudeUnifyExport.run` is reference code: the behaviour statement
`theoryMaudeUnify_behaviour` pins the export's reply to it, and it may not be
edited (`BehaviourManifest.txt`). `runFast` here is the export's code
(`Executable.maudeUnifyFor`), proved equal to it (`runFast_eq`), which is all
the behaviour statement needs.

The reference turns every answer of the port into a substitution: it
evaluates the dag of each query variable to a term, collects the terms in an
association list, and then, to write the reply, looks every variable up in
that list again and writes its term. `runFast` writes the words of each
binding straight from the answer's dags, without the terms, the list or the
lookups. It runs the port as `unifyS` (`TamarinAlgebra.Maude.Unify.MaudeUnifySparse`), which is
`unify` with a faster Diophantine basis and selections.
-/
namespace TamarinAlgebra.MaudeUnifyExport
open TotalUnifyWire MaudeUnify

variable {d : Dictionary}

/-- The words `write` gives for a term, appended to `acc`. -/
def appendTerm (t : Term d.sig) (acc : Array UInt64) : Option (Array UInt64) :=
  (write t).map fun ts => acc ++ (ts.flatMap Token.words).toArray

/-- `appendTerm (Dag.eval ρ t) acc`, without the term, where `ρ j` is the
variable `base + j` of the sort of output slot `j` (`outVar`). A
node whose argument count is not that of its symbol, which the port does not
produce, falls back to the term. -/
def emitDag (base : Nat) (ans : Answer d.sig) : Dag d.sig → Array UInt64 → Option (Array UInt64)
  | .var j, acc => (WordEncoding.pack (base + j)).map fun id =>
      ((acc.push 0).push id).push (sortCode (ans.sortAt j))
  | .atom a, acc => some (((acc.push 1).push a.val.1).push (sortCode a.val.2))
  | .free f args, acc =>
    if args.length = d.sig.arity f then do
      let acc ← args.attach.foldlM (fun acc ⟨c, _⟩ => emitDag base ans c acc) acc
      let n ← WordEncoding.pack (d.sig.arity f)
      return ((acc.push 2).push f.val).push n
    else appendTerm (Dag.eval (fun j => .var (outVar base ans j)) (.free f args)) acc
  | .comm f l r, acc => do
    let acc ← emitDag base ans l acc
    let acc ← emitDag base ans r acc
    return ((acc.push 3).push f.val).push 2
  | .ac f args, acc =>
    if args.isEmpty then appendTerm (Dag.dflt : Term d.sig) acc
    else do
      let acc ← args.attach.foldlM (fun acc ⟨c, _⟩ => emitDag base ans c acc) acc
      return (List.replicate (args.length - 1) ()).foldl
        (fun acc _ => ((acc.push 4).push f.val).push 2) acc

/-- The binding row of the variable `v` in slot `j` of an answer. -/
def rowFast (base : Nat) (ans : Answer d.sig) (entry : Variable × Nat) : Option (Array UInt64) := do
  let id ← WordEncoding.pack entry.1.id
  emitDag base ans (ans.image entry.2) #[id, sortCode entry.1.sort]

/-- The rows of one answer: an empty row, then the binding rows of the query
variables `vs` in order. -/
def armFast (vs : List Variable) (base : Nat) (ans : Answer d.sig) : Option (List (Array UInt64)) := do
  return #[] :: (← vs.zipIdx.mapM (rowFast base ans))

/-- The slots after the query's variables whose names `ranksFast` keeps in
`laterNames`. -/
def nameTable : Nat := 1024

/-- The names `ranks` gives the slots below `nameTable` that come after the
query's variables: slot `j` is named `UInt64.size + j`, whatever the query.
A constant, so it is built once per process and not on every call. -/
def laterNames : Array Nat := Array.ofFn (n := nameTable) fun j => UInt64.size + j.val

/-- `ranks`, with the names of the query's variables computed once per call
and those of the later slots below `nameTable` read from `laterNames`. Such a
name is a number above every word, which takes an allocation each time it is
computed; tabling it per call allocated `nameTable` of them on every call, of
which a unification of the prover reads a few. -/
def ranksFast (w : Array (Array UInt64)) (vs : List Variable) : Ranks d.sig :=
  let r := ranks (d := d) w vs
  let table : Array Nat := Array.ofFn (n := vs.length) fun j => r.name j.val
  { r with name := fun j =>
      if h : j < table.size then table[j]
      else if h' : j < laterNames.size then laterNames[j] else r.name j }

theorem ranksFast_eq (w : Array (Array UInt64)) (vs : List Variable) :
    ranksFast (d := d) w vs = ranks w vs := by
  have names : (fun j => if h : j < (Array.ofFn (n := vs.length)
      fun j => (ranks (d := d) w vs).name j.val).size then
        (Array.ofFn (n := vs.length) fun j => (ranks (d := d) w vs).name j.val)[j]
      else if h' : j < laterNames.size then laterNames[j]
      else (ranks (d := d) w vs).name j) = (ranks (d := d) w vs).name := by
    funext j
    split
    · simp
    · split
      · rename_i out _
        have none : vs[j]? = none := List.getElem?_eq_none (by simpa using out)
        simp [laterNames, ranks, none]
      · rfl
  unfold ranksFast
  simp only [names]

/-- `answer`, writing the reply straight from the port's answers. -/
def answerFast [Interrupt] (w : Array (Array UInt64)) (fuel : Nat) (p : Problem d.sig) :
    Array (Array UInt64) :=
  let vs := slotOrder w p
  let r := ranks w vs
  match unifyS (ranksFast w vs) fuel (sortsOf vs) (dagsOf r vs p) with
  | .ok answers =>
    match answers.mapM (armFast vs (VariablePermutation.freshBound vs)) with
    | some rows => (#[1] :: rows.flatten).toArray
    | none => gaveUp
  | .fail => #[#[1]]
  | .gaveUp => gaveUp

/-- `run` with `answerFast`. -/
def runFast [Interrupt] (decls : Array UInt64) (w : Array (Array UInt64)) (fuel : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  match input decls nodes roots with
  | some ⟨_, p⟩ => answerFast w fuel.toNat p
  | none => #[#[0]]

/-! ## `runFast` is `run` -/

private theorem push3 (acc : Array UInt64) (a b c : UInt64) :
    ((acc.push a).push b).push c = acc ++ #[a, b, c] := by
  apply Array.toList_inj.mp
  simp

private theorem children (base : Nat) (ans : Answer d.sig) (args : List (Dag d.sig))
    (ih : ∀ c ∈ args, ∀ acc, emitDag base ans c acc = appendTerm (Dag.eval (fun j => .var (outVar base ans j)) c) acc)
    (xs : List {c // c ∈ args}) (acc : Array UInt64) :
    xs.foldlM (fun acc (x : {c // c ∈ args}) => emitDag base ans x.val acc) acc =
      (xs.mapM fun x => write (Dag.eval (fun j => .var (outVar base ans j)) x.val)).map
        fun cs => acc ++ (cs.flatten.flatMap Token.words).toArray := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs step =>
    rw [List.foldlM_cons, List.mapM_cons, ih x.val x.property, appendTerm]
    cases write (Dag.eval (fun j => .var (outVar base ans j)) x.val) with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, step]
      cases xs.mapM (fun x => write (Dag.eval (fun j => .var (outVar base ans j)) x.val)) with
      | none => rfl
      | some cs => simp [Array.append_assoc]

private theorem finRange_getD {α : Type} (l : List α) (x : α) {n : Nat} (h : l.length = n) :
    (List.finRange n).map (fun i => l.getD i.val x) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

private theorem mapM_finRange_getD {α β : Type} (g : α → Option β) (l : List α) (x : α) {n : Nat}
    (h : l.length = n) : (List.finRange n).mapM (fun i => g (l.getD i.val x)) = l.mapM g := by
  have e : (List.finRange n).mapM (fun i => g (l.getD i.val x)) =
      ((List.finRange n).map fun i => l.getD i.val x).mapM g := by
    rw [List.mapM_map]; rfl
  rw [e, finRange_getD l x h]

private theorem mapM_attach_val {α β : Type} (g : α → Option β) (l : List α) :
    l.attach.mapM (fun x => g x.val) = l.mapM g := by
  have e : l.attach.mapM (fun x => g x.val) = (l.attach.map Subtype.val).mapM g := by
    rw [List.mapM_map]; rfl
  rw [e, List.attach_map_subtype_val]

private theorem write_fold (f : d.sig.ACSym) (t : Term d.sig) (ts : List (Term d.sig)) :
    write (ACRepresentation.fold f t ts) =
      (do
        let a ← write t
        let bs ← ts.mapM write
        return a ++ bs.flatten ++ List.replicate ts.length ⟨4, f.val, 2⟩ : Option (List Token)) := by
  induction ts generalizing t with
  | nil => cases h : write t <;> simp [ACRepresentation.fold, h]
  | cons u us step =>
    simp only [ACRepresentation.fold, write, step, List.mapM_cons]
    cases write t <;> cases write u <;> cases us.mapM write <;> simp [List.replicate_succ']

private theorem pushes (f : UInt64) (n : Nat) (acc : Array UInt64) :
    (List.replicate n ()).foldl (fun acc _ => ((acc.push 4).push f).push 2) acc =
      acc ++ ((List.replicate n (⟨4, f, 2⟩ : Token)).flatMap Token.words).toArray := by
  induction n generalizing acc with
  | zero => simp
  | succ n step =>
    rw [List.replicate_succ, List.foldl_cons, step, push3]
    simp [List.replicate_succ, Token.words, Array.append_assoc]

theorem emitDag_eq (base : Nat) (ans : Answer d.sig) (t : Dag d.sig) (acc : Array UInt64) :
    emitDag base ans t acc = appendTerm (Dag.eval (fun j => .var (outVar base ans j)) t) acc := by
  induction t using Dag.induct' generalizing acc with
  | var j =>
    rw [emitDag, Dag.eval_var, appendTerm, outVar]
    cases h : WordEncoding.pack (base + j) <;> simp [h, write, Token.words, push3]
  | atom a => simp [emitDag, Dag.eval_atom, appendTerm, write, Token.words, push3]
  | free f args ih =>
    rw [emitDag]
    split
    · next same =>
      rw [Dag.eval_free, appendTerm, children base ans args (fun c hc acc => ih c hc acc)]
      simp only [write]
      rw [mapM_finRange_getD write _ _ (by simpa using same), mapM_attach_val
        (fun c => write (Dag.eval (fun j => .var (outVar base ans j)) c)), List.mapM_map]
      simp only [Function.comp_def]
      cases h : args.mapM (fun c => write (Dag.eval (fun j => .var (outVar base ans j)) c)) <;>
        cases WordEncoding.pack (d.sig.arity f) <;> simp [Token.words, push3]
    · rfl
  | comm f l r il ir =>
    simp only [emitDag, il, ir, Dag.eval_comm, appendTerm, write, bind_pure_comp, Option.bind_eq_bind]
    cases write (Dag.eval (fun j => .var (outVar base ans j)) l) with
    | none => rfl
    | some a =>
      cases write (Dag.eval (fun j => .var (outVar base ans j)) r) with
      | none => rfl
      | some b => simp [Token.words, push3, Array.append_assoc]
  | ac f args ih =>
    rw [emitDag]
    split
    · next empty =>
      rw [List.isEmpty_iff] at empty
      subst empty
      rw [Dag.eval_ac]
      rfl
    · next nonempty =>
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using nonempty)
      rw [Dag.eval_ac, children base ans _ (fun c hc acc => ih c hc acc),
        mapM_attach_val (fun c => write (Dag.eval (fun j => .var (outVar base ans j)) c))]
      simp only [List.map_cons, Dag.product, appendTerm, write_fold, List.mapM_map, List.mapM_cons,
        List.length_cons, Nat.add_sub_cancel, Function.comp_def]
      cases write (Dag.eval (fun j => .var (outVar base ans j)) c) <;>
        cases cs.mapM (fun c => write (Dag.eval (fun j => .var (outVar base ans j)) c)) <;>
        simp [pushes, Array.append_assoc]

private theorem mapM_zipIdx {α β : Type} (f : α → Option β) (g : α × Nat → Option β) :
    ∀ (l : List α) (n : Nat), (∀ j (h : j < l.length), f l[j] = g (l[j], n + j)) →
      l.mapM f = (l.zipIdx n).mapM g
  | [], _, _ => rfl
  | a :: l, n, h => by
    have head := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at head
    rw [List.zipIdx_cons, List.mapM_cons, List.mapM_cons, head,
      mapM_zipIdx f g l (n + 1) fun j hj => by
        have step := h (j + 1) (by simpa using hj)
        rw [List.getElem_cons_succ] at step
        rw [step, Nat.add_assoc, Nat.add_comm 1 j]]

/-- One answer's rows are those the reference writes for its substitution. -/
theorem armFast_eq (vs : List Variable) (nodup : vs.Nodup) (base : Nat) (ans : Answer d.sig) (hs) :
    arm vs (Substitution.fromBindings (vs.map fun v => (v, answerImage vs base ans v)) hs) =
      armFast vs base ans := by
  have rows : vs.mapM (binding (Substitution.fromBindings
      (vs.map fun v => (v, answerImage vs base ans v)) hs)) = vs.zipIdx.mapM (rowFast base ans) := by
    apply mapM_zipIdx _ _ vs 0
    intro j hj
    simp only [binding, rowFast, Substitution.fromBindings, Substitution.lookupBinding_tabulate,
      List.getElem_mem, ite_true, answerImage, nodup.idxOf_getElem, Nat.zero_add, emitDag_eq,
      appendTerm]
    cases WordEncoding.pack vs[j].id <;>
      cases write (Dag.eval (fun j => .var (outVar base ans j)) (ans.image j)) <;> simp
  simp only [arm, armFast, rows]

/-- `answerFast` is the reference `answer`. -/
theorem answerFast_eq [Interrupt] (w : Array (Array UInt64)) (fuel : Nat) (p : Problem d.sig) :
    answerFast w fuel p = answer w fuel p := by
  unfold answerFast answer portSolveWith
  dsimp only
  rw [ranksFast_eq, unifyS_eq (ranks w (slotOrder w p))]
  split
  · rename_i answers hu
    symm
    split
    · rename_i packed hp
      split at hp
      · rename_i same hs
        rw [hu] at hs
        cases hs
        cases hp
        simp only [Interrupt.map, packIn, List.nil_append, List.mapM_map, Function.comp_def,
          armFast_eq _ (slotOrder_nodup w p), mapM_attach_val (armFast (slotOrder w p) _)]
        cases answers.mapM (armFast (slotOrder w p) (VariablePermutation.freshBound (slotOrder w p))) <;>
          rfl
      all_goals
        rename_i hs
        rw [hu] at hs
        cases hs
    · rename_i hp
      split at hp
      · cases hp
      all_goals
        rename_i hs
        rw [hu] at hs
        cases hs
  · rename_i hu
    symm
    split
    · rename_i packed hp
      split at hp
      · rename_i hs
        rw [hu] at hs
        cases hs
      · cases hp
        rfl
      · cases hp
    · rename_i hp
      split at hp
      · rename_i hs
        rw [hu] at hs
        cases hs
      · cases hp
      · rename_i hs
        rw [hu] at hs
        cases hs
  · rename_i hu
    symm
    split
    · rename_i packed hp
      split at hp
      · rename_i hs
        rw [hu] at hs
        cases hs
      · rename_i hs
        rw [hu] at hs
        cases hs
      · cases hp
    · rfl

/-- The export's code is the reference. -/
theorem runFast_eq : @runFast = @run := by
  funext i decls w fuel nodes roots
  rcases h : input decls nodes roots with _ | ⟨d, p⟩ <;> simp only [runFast, run, h, answerFast_eq]

end TamarinAlgebra.MaudeUnifyExport
