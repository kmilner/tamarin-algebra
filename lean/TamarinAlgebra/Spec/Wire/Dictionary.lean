import TamarinAlgebra.Runtime.Wire.Whole
import TamarinAlgebra.Spec.Unification

/-!
# Reading a term packet

The exports receive numbers. A request declares its operators (words read by
`Whole.declarations`, of the runtime module `TamarinAlgebra.Runtime.Wire.Whole`)
and lists its terms as the rows of a graph in which a row names earlier rows
only. `Dictionary` holds the declarations and names of one request, and
`Dictionary.sig` is the signature they denote; `leaf`, `app` and `node` read
one row, `graph` all rows, and `input` the rows with the roots of the
equations, as a `Problem` over that signature. Sorts are numbered pub 0,
fresh 1, msg 2, node 3, nat 4 (`sortOf`). An AC row with more than two
children is the product `ACRepresentation.fold` builds. `Token` is a word
triple of a reply.

The lemmas at the end (`app_free` to `app_kind`) describe what one row decodes
to. They are here because they mention the private `resolve` and `atom`.
-/

namespace TamarinAlgebra.TotalUnifyWire
open Whole

def sortCode : SortId → UInt64
  | .pub => 0 | .fresh => 1 | .msg => 2 | .node => 3 | .nat => 4

def sortOf (n : UInt64) : SortId :=
  if n == 0 then .pub else if n == 1 then .fresh else if n == 2 then .msg
  else if n == 3 then .node else .nat

def decl (ds : List Decl) (k id : UInt64) :=
  ds.find? (fun d => d.kind == k && d.id == id)

abbrev Symbol (ds : List Decl) (k : UInt64) := { id : UInt64 // (decl ds k id).isSome }

private def resolve (ds : List Decl) (k id : UInt64) : Option (Symbol ds k) :=
  if h : (decl ds k id).isSome then some ⟨id,h⟩ else none

theorem resolve_some {ds : List Decl} {k id : UInt64} (h : (decl ds k id).isSome) :
    resolve ds k id = some ⟨id, h⟩ := by
  simp [resolve, h]

def info {ds k} (f : Symbol ds k) := (decl ds k f.val).get f.property

structure Dictionary where
  decls : List Decl
  atoms : List (UInt64 × SortId)

abbrev Dictionary.sig (d : Dictionary) : Signature where
  FreeSym := Symbol d.decls 2
  CSym := Symbol d.decls 3
  ACSym := Symbol d.decls 4
  Atom := { a : UInt64 × SortId // a ∈ d.atoms }
  arity f := (info f).inputs.length
  inputSort f i := sortOf ((info f).inputs.get i)
  outputSort f := sortOf (info f).output
  cSort f := sortOf (info f).output
  acSort f := sortOf (info f).output
  atomSort a := a.val.2

private def atom (d : Dictionary) (id : UInt64) (s : SortId) : Option d.sig.Atom :=
  if h : (id,s) ∈ d.atoms then some ⟨(id,s),h⟩ else none

theorem atom_some {d : Dictionary} {id : UInt64} {s : SortId} (h : (id,s) ∈ d.atoms) :
    atom d id s = some ⟨(id,s),h⟩ := by
  simp [atom, h]

def leaf (d : Dictionary) (k id arg : UInt64) : Option (Term d.sig) := do
  guard (arg ≤ 4)
  if k == 0 then return .var ⟨id.toNat,sortOf arg⟩
  if k == 1 then return .atom (← atom d id (sortOf arg))
  none

def app (d : Dictionary) (k id : UInt64) (children : List (Term d.sig)) :
    Option (Term d.sig) := do
  if k == 2 then
    let f ← resolve d.decls 2 id
    if h : children.length = d.sig.arity f then
      return .free f fun i => children.get ⟨i.val,h.symm ▸ i.isLt⟩
    else none
  else if k == 3 then
    let f ← resolve d.decls 3 id
    let [l,r] := children | none
    return .comm f l r
  else if k == 4 then
    let f ← resolve d.decls 4 id
    let l :: r :: rs := children | none
    return .ac f l (ACRepresentation.fold f r rs)
  else none

def node (d : Dictionary) (prior : Array (Term d.sig)) (row : Array UInt64) := do
  let k :: id :: tail := row.toList | none
  if k ≤ 1 then
    let [arg] := tail | none
    leaf d k id arg
  else
    app d k id (← tail.mapM (fun (i : UInt64) => prior[i.toNat]?))

def equations {s : Signature} (ts : Array (Term s)) : List UInt64 → Option (Problem s)
  | [] => some []
  | i :: j :: rest => do return ⟨← ts[i.toNat]?,← ts[j.toNat]?⟩ :: (← equations ts rest)
  | [_] => none

def graph (decls : Array UInt64) (nodes : Array (Array UInt64)) :
    Option ((d : Dictionary) × Array (Term d.sig)) := do
  let ds ← declarations decls.toList
  let atoms := nodes.toList.filterMap fun row => match row.toList with
    | [1,id,s] => some (id,sortOf s)
    | _ => none
  let d : Dictionary := ⟨ds,atoms.eraseDups⟩
  let ts ← nodes.foldlM (fun acc r => do return acc.push (← node d acc r)) #[]
  return ⟨d,ts⟩

def input (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    Option ((d : Dictionary) × Problem d.sig) := do
  let ⟨d,ts⟩ ← graph decls nodes
  return ⟨d,← equations ts roots.toList⟩

/-- Postorder triples. The third word is a sort for a leaf and a child
count for an application. Only natural-number fields need checked packing. -/
structure Token where
  kind : UInt64
  id : UInt64
  arg : UInt64
  deriving DecidableEq

def Token.words (t : Token) := [t.kind,t.id,t.arg]

theorem app_free {d : Dictionary} (f : d.sig.FreeSym) (args : Fin (d.sig.arity f) → Term d.sig) :
    app d 2 f.val (List.ofFn args) = some (.free f args) := by
  simp [app,resolve,f.property,List.get_eq_getElem,List.getElem_ofFn]

theorem app_comm {d : Dictionary} (f : d.sig.CSym) (l r : Term d.sig) :
    app d 3 f.val [l,r] = some (.comm f l r) := by simp [app,resolve,f.property]

theorem app_ac {d : Dictionary} (f : d.sig.ACSym) (l r : Term d.sig) :
    app d 4 f.val [l,r] = some (.ac f l r) := by simp [app,resolve,f.property,ACRepresentation.fold]

theorem leaf_var {d : Dictionary} (id : UInt64) (s : SortId) :
    leaf d 0 id (sortCode s) = some (.var ⟨id.toNat,s⟩) := by cases s <;> rfl

theorem leaf_atom {d : Dictionary} (a : d.sig.Atom) :
    leaf d 1 a.val.1 (sortCode a.val.2) = some (.atom a) := by
  rcases a with ⟨⟨i,k⟩,h⟩
  cases k <;> simp [leaf,atom,sortCode,sortOf,h,guard]

/-- A variable or an atom is all a leaf can be. -/
theorem leaf_subst {d : Dictionary} (ρ : Variable → Term d.sig) (k id arg : UInt64) (t : Term d.sig)
    (h : leaf d k id arg = some t) (rigid : (k == 0) = false) : t.subst ρ = t := by
  unfold leaf at h
  by_cases fits : arg ≤ 4
  · simp only [fits, guard, ↓reduceIte, rigid, Bool.false_eq_true, pure, bind, Option.bind] at h
    by_cases one : (k == 1) = true
    · simp only [one, ↓reduceIte] at h
      cases found : atom d id (sortOf arg) with
      | none => simp [found] at h
      | some a =>
        simp only [found, Option.some.injEq] at h
        subst h
        rfl
    · simp [one] at h
  · simp [fits, guard, failure] at h

/-- Building an application commutes with a substitution of its children. -/
theorem app_subst {d : Dictionary} (ρ : Variable → Term d.sig) (k id : UInt64) (cs : List (Term d.sig)) :
    app d k id (cs.map (Term.subst ρ)) = (app d k id cs).map (Term.subst ρ) := by
  unfold app
  by_cases free : (k == 2) = true
  · simp only [free, ↓reduceIte, bind, Option.bind]
    cases resolve d.decls 2 id with
    | none => rfl
    | some f =>
      by_cases len : cs.length = d.sig.arity f
      · simp only [List.length_map, len, ↓reduceDIte, pure, Option.map_some, Option.some.injEq, Term.subst]
        congr 1
        funext i
        simp
      · simp [len]
  · by_cases comm : (k == 3) = true
    · simp only [free, comm, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
      cases resolve d.decls 3 id with
      | none => rfl
      | some f =>
        match cs with
        | [] | [_] | _ :: _ :: _ :: _ => rfl
        | [l, r] => rfl
    · by_cases ac : (k == 4) = true
      · simp only [free, comm, ac, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
        cases resolve d.decls 4 id with
        | none => rfl
        | some f =>
          match cs with
          | [] | [_] => rfl
          | l :: r :: rs =>
            simp only [List.map_cons, pure, Option.map_some, Option.some.injEq, Term.subst]
            congr 1
            induction rs generalizing r with
            | nil => rfl
            | cons x xs ih => simp only [List.map_cons, ACRepresentation.fold, Term.subst, ih]
      · simp [free, comm, ac]

/-- The variables of an application are those of its children. -/
theorem app_occurs {d : Dictionary} {k id : UInt64} {cs : List (Term d.sig)} {t : Term d.sig}
    (h : app d k id cs = some t) (w : Variable) : t.Occurs w ↔ ∃ c ∈ cs, c.Occurs w := by
  unfold app at h
  by_cases free : (k == 2) = true
  · simp only [free, ↓reduceIte, bind, Option.bind] at h
    cases found : resolve d.decls 2 id with
    | none => simp [found] at h
    | some f =>
      simp only [found] at h
      by_cases len : cs.length = d.sig.arity f
      · simp only [len, ↓reduceDIte, pure, Option.some.injEq] at h
        subst h
        constructor
        · rintro ⟨i, occ⟩
          exact ⟨_, List.get_mem _ _, occ⟩
        · rintro ⟨c, mem, occ⟩
          obtain ⟨n, rfl⟩ := List.mem_iff_get.mp mem
          exact ⟨⟨n.val, len ▸ n.isLt⟩, occ⟩
      · simp [len] at h
  · by_cases comm : (k == 3) = true
    · simp only [free, comm, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
      cases found : resolve d.decls 3 id with
      | none => simp [found] at h
      | some f =>
        simp only [found] at h
        match cs, h with
        | [l, r], h =>
          simp only [pure, Option.some.injEq] at h
          subst h
          simp [Term.Occurs]
    · by_cases ac : (k == 4) = true
      · simp only [free, comm, ac, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
        cases found : resolve d.decls 4 id with
        | none => simp [found] at h
        | some f =>
          simp only [found] at h
          match cs, h with
          | l :: r :: rs, h =>
            simp only [pure, Option.some.injEq] at h
            subst h
            have fold : ∀ (a : Term d.sig) (as : List (Term d.sig)),
                (ACRepresentation.fold f a as).Occurs w ↔ a.Occurs w ∨ ∃ c ∈ as, c.Occurs w := by
              intro a as
              induction as generalizing a with
              | nil => simp [ACRepresentation.fold]
              | cons b bs ih => simp [ACRepresentation.fold, Term.Occurs, ih]
            simp [Term.Occurs, fold]
      · simp [free, comm, ac] at h

/-- A leaf of kind 0 is the variable its words name. -/
theorem leaf_zero {d : Dictionary} {k id arg : UInt64} {t : Term d.sig}
    (h : leaf d k id arg = some t) (zero : (k == 0) = true) : t = .var ⟨id.toNat, sortOf arg⟩ := by
  unfold leaf at h
  by_cases fits : arg ≤ 4
  · simp only [fits, guard, ↓reduceIte, zero, pure, bind, Option.bind, Option.some.injEq] at h
    exact h.symm
  · simp [fits, guard, failure] at h

/-- A leaf of another kind has no variable. -/
theorem leaf_rigid {d : Dictionary} {k id arg : UInt64} {t : Term d.sig}
    (h : leaf d k id arg = some t) (rigid : (k == 0) = false) (w : Variable) : ¬ t.Occurs w := by
  unfold leaf at h
  by_cases fits : arg ≤ 4
  · simp only [fits, guard, ↓reduceIte, rigid, Bool.false_eq_true, pure, bind, Option.bind] at h
    by_cases one : (k == 1) = true
    · simp only [one, ↓reduceIte] at h
      cases found : atom d id (sortOf arg) with
      | none => simp [found] at h
      | some a =>
        simp only [found, Option.some.injEq] at h
        subst h
        exact fun occ => occ
    · simp [one] at h
  · simp [fits, guard, failure] at h

/-- Only the kinds 2, 3 and 4 build an application. -/
theorem app_kind {d : Dictionary} {k id : UInt64} {cs : List (Term d.sig)} {t : Term d.sig}
    (h : app d k id cs = some t) : (k == 2) = true ∨ (k == 3) = true ∨ (k == 4) = true := by
  unfold app at h
  by_cases free : (k == 2) = true
  · exact .inl free
  · by_cases comm : (k == 3) = true
    · exact .inr (.inl comm)
    · by_cases ac : (k == 4) = true
      · exact .inr (.inr ac)
      · simp [free, comm, ac] at h

end TamarinAlgebra.TotalUnifyWire
