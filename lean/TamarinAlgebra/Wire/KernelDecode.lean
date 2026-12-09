import TamarinAlgebra.Spec.Wire.Tables

/-! # Reading packets in the kernel

A proof that evaluates an export in the kernel (`decide +kernel`) reads its
packet with the readers of `Spec/Wire/`, which collect the terms of the rows
with `Array.push` and look earlier rows up with `prior[i]?`. In the kernel an
array is a list: a push appends at the end of the list built by the pushes
before it and a lookup walks that list, so reading the 92 rows of the
Diffie–Hellman table took about a second, and the rows of a protocol rule's
variant check about as long again. The readers here keep the terms read so far
in a list in reverse, which the kernel extends and reads without copying:
`graphR` is `TotalUnifyWire.graph` (`graphR_eq`), `SessionWire.extendR` is
`SessionWire.extend` (`extendR_eq`), and the `inputR` of each reader is its
`input`. The runs of the exports read with these and the compiled code keeps
the readers of `Spec/Wire/` (`@[csimp]`). -/

namespace TamarinAlgebra.TotalUnifyWire
open Whole

/-- The term of row `i` among the terms of the earlier rows, listed in reverse. -/
def priorR {α : Type} (prior : List α) (i : UInt64) : Option α :=
  if i.toNat < prior.length then prior[prior.length - 1 - i.toNat]? else none

theorem priorR_eq {α : Type} (prior : List α) (i : UInt64) :
    priorR prior i = (⟨prior.reverse⟩ : Array α)[i.toNat]? := by
  simp only [priorR, List.getElem?_toArray]
  split
  · next h => rw [List.getElem?_reverse h]
  · next h => exact (List.getElem?_eq_none (by simpa using h)).symm

/-- `node` on the terms of the earlier rows listed in reverse. -/
def nodeR (d : Dictionary) (prior : List (Term d.sig)) (row : Array UInt64) : Option (Term d.sig) := do
  let k :: id :: tail := row.toList | none
  if k ≤ 1 then
    let [arg] := tail | none
    leaf d k id arg
  else
    app d k id (← tail.mapM (priorR prior))

theorem nodeR_eq (d : Dictionary) (prior : List (Term d.sig)) (row : Array UInt64) :
    nodeR d prior row = node d ⟨prior.reverse⟩ row := by
  have : priorR prior = fun (i : UInt64) => (⟨prior.reverse⟩ : Array (Term d.sig))[i.toNat]? :=
    funext (priorR_eq prior)
  unfold nodeR node
  rw [this]
  rfl

def graphR (decls : Array UInt64) (nodes : Array (Array UInt64)) :
    Option ((d : Dictionary) × Array (Term d.sig)) := do
  let ds ← declarations decls.toList
  let atoms := nodes.toList.filterMap fun row => match row.toList with
    | [1,id,s] => some (id,sortOf s)
    | _ => none
  let d : Dictionary := ⟨ds,atoms.eraseDups⟩
  let ts ← nodes.toList.foldlM (fun (acc : List (Term d.sig)) r => do return (← nodeR d acc r) :: acc) []
  return ⟨d,⟨ts.reverse⟩⟩

private theorem fold_eq (d : Dictionary) : ∀ (l : List (Array UInt64)) (acc : List (Term d.sig)),
    (l.foldlM (fun acc r => do return (← nodeR d acc r) :: acc) acc).map (fun (ts : List (Term d.sig)) => (⟨ts.reverse⟩ : Array _)) =
      l.foldlM (fun (acc : Array (Term d.sig)) r => do return acc.push (← node d acc r)) ⟨acc.reverse⟩
  | [], acc => rfl
  | r :: rest, acc => by
    simp only [List.foldlM_cons, nodeR_eq]
    cases node d ⟨acc.reverse⟩ r with
    | none => rfl
    | some t =>
      have := fold_eq d rest (t :: acc)
      simp only [List.reverse_cons] at this
      simpa [Array.push, nodeR_eq] using this

theorem graphR_eq (decls : Array UInt64) (nodes : Array (Array UInt64)) :
    graphR decls nodes = graph decls nodes := by
  have key : ∀ d : Dictionary,
      ((nodes.toList.foldlM (fun (acc : List (Term d.sig)) r => do return (← nodeR d acc r) :: acc) []).bind
        fun ts => some (⟨d, ⟨ts.reverse⟩⟩ : (d : Dictionary) × Array (Term d.sig))) =
      ((nodes.toList.foldlM (fun (acc : Array (Term d.sig)) r => do return acc.push (← node d acc r)) #[]).bind
        fun ts => some (⟨d, ts⟩ : (d : Dictionary) × Array (Term d.sig))) := by
    intro d
    have h : ((nodes.toList.foldlM (m := Option) (fun (acc : List (Term d.sig)) r => do return (← nodeR d acc r) :: acc) []).map
          (fun (ts : List (Term d.sig)) => (⟨ts.reverse⟩ : Array _))) =
        nodes.toList.foldlM (m := Option) (fun (acc : Array (Term d.sig)) r => do return acc.push (← node d acc r)) #[] :=
      fold_eq d nodes.toList []
    rw [← h]
    cases nodes.toList.foldlM (m := Option) (fun (acc : List (Term d.sig)) r => do return (← nodeR d acc r) :: acc) [] <;> rfl
  unfold graphR graph
  simp only [← Array.foldlM_toList]
  cases declarations decls.toList with
  | none => rfl
  | some ds => exact key _
end TamarinAlgebra.TotalUnifyWire

namespace TamarinAlgebra.TotalUnifyWire

/-- `input`, read with `graphR`. -/
def inputR (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    Option ((d : Dictionary) × Problem d.sig) := do
  let ⟨d,ts⟩ ← graphR decls nodes
  return ⟨d,← equations ts roots.toList⟩

theorem inputR_eq (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    inputR decls nodes roots = input decls nodes roots := by
  simp only [inputR, input, graphR_eq]

@[csimp] theorem inputR_eq_input : @inputR = @input := by
  funext decls nodes roots
  exact inputR_eq decls nodes roots

end TamarinAlgebra.TotalUnifyWire

namespace TamarinAlgebra.TableWire

/-- `input`, read with `graphR`. -/
def inputR (decls : Array UInt64) (nodes : Array (Array UInt64)) (pairs observed : Array UInt64) :
    Option ((d : TotalUnifyWire.Dictionary) × List (Equation d.sig) × List (Term d.sig)) := do
  let ⟨d,ts⟩ ← TotalUnifyWire.graphR decls nodes
  let rules ← TotalUnifyWire.equations ts pairs.toList
  let terms ← observed.toList.mapM fun id => ts[id.toNat]?
  return ⟨d,rules,terms⟩

theorem inputR_eq (decls : Array UInt64) (nodes : Array (Array UInt64)) (pairs observed : Array UInt64) :
    inputR decls nodes pairs observed = input decls nodes pairs observed := by
  simp only [inputR, input, TotalUnifyWire.graphR_eq]

@[csimp] theorem inputR_eq_input : @inputR = @input := by
  funext decls nodes pairs observed
  exact inputR_eq decls nodes pairs observed

end TamarinAlgebra.TableWire

namespace TamarinAlgebra.SessionWire
open TotalUnifyWire TableAmbient

variable {d : Dictionary}

/-- `fetch` on the terms of the earlier further rows, listed in reverse. -/
def fetchR (base : Array (Term d.sig)) (more : List (Term (sig d))) (i : Nat) :
    Option (Term (sig d)) :=
  if h : i < base.size then some (liftTerm base[i]) else
    if i - base.size < more.length then more[more.length - 1 - (i - base.size)]? else none

theorem fetchR_eq (base : Array (Term d.sig)) (more : List (Term (sig d))) (i : Nat) :
    fetchR base more i = fetch base ⟨more.reverse⟩ i := by
  unfold fetchR fetch
  split
  · rfl
  · simp only [List.getElem?_toArray]
    split
    · next h => rw [List.getElem?_reverse h]
    · next h => exact (List.getElem?_eq_none (by simpa using h)).symm

/-- `node` on the terms of the earlier further rows, listed in reverse. -/
def nodeR (base : Array (Term d.sig)) (more : List (Term (sig d))) (row : Array UInt64) :
    Option (Term (sig d)) := do
  let k :: id :: tail := row.toList | none
  if k ≤ 1 then
    let [arg] := tail | none
    leaf d k id arg
  else
    app d k id (← tail.mapM (fun (i : UInt64) => fetchR base more i.toNat))

theorem nodeR_eq (base : Array (Term d.sig)) (more : List (Term (sig d))) (row : Array UInt64) :
    nodeR base more row = node base ⟨more.reverse⟩ row := by
  have : (fun (i : UInt64) => fetchR base more i.toNat) =
      fun (i : UInt64) => fetch base ⟨more.reverse⟩ i.toNat := funext fun i => fetchR_eq base more i.toNat
  unfold nodeR node
  rw [this]
  rfl

/-- `extend`, the terms collected in reverse. -/
def extendR (base : Array (Term d.sig)) (extra : Array (Array UInt64)) :
    Option (Array (Term (sig d))) :=
  (extra.toList.foldlM (fun (acc : List (Term (sig d))) r => do return (← nodeR base acc r) :: acc) []).map
    fun (more : List (Term (sig d))) => ⟨more.reverse⟩

private theorem extend_fold (base : Array (Term d.sig)) : ∀ (l : List (Array UInt64)) (acc : List (Term (sig d))),
    (l.foldlM (m := Option) (fun (acc : List (Term (sig d))) r => do return (← nodeR base acc r) :: acc) acc).map
        (fun (more : List (Term (sig d))) => (⟨more.reverse⟩ : Array _)) =
      l.foldlM (fun (acc : Array (Term (sig d))) r => do return acc.push (← node base acc r)) ⟨acc.reverse⟩
  | [], acc => rfl
  | r :: rest, acc => by
    simp only [List.foldlM_cons, nodeR_eq]
    cases node base ⟨acc.reverse⟩ r with
    | none => rfl
    | some t =>
      have := extend_fold base rest (t :: acc)
      simp only [List.reverse_cons] at this
      simpa [Array.push, nodeR_eq] using this

theorem extendR_eq (base : Array (Term d.sig)) (extra : Array (Array UInt64)) :
    extendR base extra = extend base extra := by
  unfold extendR extend
  rw [← Array.foldlM_toList]
  exact extend_fold base extra.toList []

end TamarinAlgebra.SessionWire

namespace TamarinAlgebra.SessionReductionWire
open TotalUnifyWire TableAmbient SessionWire

/-- `input`, read with `graphR` and `extendR`. -/
def inputR (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (root : UInt64) :
    Option ((d : Dictionary) × Problem d.sig × Term (sig d)) := do
  let ⟨d,ts⟩ ← graphR ds ns
  let rules ← equations ts es.toList
  let more ← extendR ts extra
  let t ← fetch ts more root.toNat
  return ⟨d,rules,t⟩

theorem inputR_eq (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (root : UInt64) :
    inputR ds ns es extra root = input ds ns es extra root := by
  simp only [inputR, input, graphR_eq, extendR_eq]

@[csimp] theorem inputR_eq_input : @inputR = @input := by
  funext ds ns es extra root
  exact inputR_eq ds ns es extra root

end TamarinAlgebra.SessionReductionWire

namespace TamarinAlgebra.SessionVariantCheckWire
open TotalUnifyWire TableAmbient SessionWire

/-- `input`, read with `graphR` and `extendR`. -/
def inputR (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (observed : Array UInt64) (family : Array (Array UInt64)) :
    Option ((d : Dictionary) × Problem d.sig × List (Term (sig d)) × List (Substitution (sig d))) := do
  let ⟨d,ts⟩ ← graphR ds ns
  let rules ← equations ts es.toList
  let more ← extendR ts extra
  let terms ← observed.toList.mapM fun id => fetch ts more id.toNat
  let members ← family.toList.mapM fun row =>
    (pairs ts more row.toList).bind VariantCheckWire.assign
  return ⟨d,rules,terms,members⟩

theorem inputR_eq (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (observed : Array UInt64) (family : Array (Array UInt64)) :
    inputR ds ns es extra observed family = input ds ns es extra observed family := by
  simp only [inputR, input, graphR_eq, extendR_eq]

@[csimp] theorem inputR_eq_input : @inputR = @input := by
  funext ds ns es extra observed family
  exact inputR_eq ds ns es extra observed family

end TamarinAlgebra.SessionVariantCheckWire
