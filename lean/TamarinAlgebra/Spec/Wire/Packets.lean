import TamarinAlgebra.Spec.Wire.Dictionary

/-!
# Reading replies and other packets

* `TotalUnifyWire.Packet`: how a reply of the unifier is read. A binding row
  is a variable followed by its image in postfix tokens (`tokenize`, `step`,
  `execute`, `readBinding`); `Decodes p wire answers` says that `wire` is a
  status row followed by the rows of each member of `answers`, which bind the
  query's variables in order (`Payload`). `Overflows` is the condition under
  which the unifier may decline because the variables it adds do not fit in
  64 bits.
* `TableWire.input`: a rewrite table and its observations in one packet.
* `CheckedReductionWire.Decodes`: how the reply of a reduction is read.
* `PackedConjunction`: a conjunction packed under Maude's free list
  constructors, as Tamarin writes it (`Spine`, `input`), and the rows of the
  unpacked equations (`emit`); `Correct` is the statement of the unpacking
  export.
-/

namespace TamarinAlgebra.TotalUnifyWire.Packet
variable {d : Dictionary}

def tokenize : List UInt64 → Option (List Token)
  | [] => some []
  | k :: id :: a :: rest => do return ⟨k,id,a⟩ :: (← tokenize rest)
  | _ => none

def step (d : Dictionary) (stack : List (Term d.sig)) (t : Token) :
    Option (List (Term d.sig)) := do
  if t.kind ≤ 1 then return (← leaf d t.kind t.id t.arg) :: stack
  let n := t.arg.toNat
  guard (n ≤ stack.length)
  return (← app d t.kind t.id ((stack.take n).reverse)) :: stack.drop n

def execute (d : Dictionary) (code : List Token) (stack : List (Term d.sig)) :=
  code.foldlM (step d) stack

def readBinding (d : Dictionary) (row : Array UInt64) : Option (Variable × Term d.sig) := do
  let v :: s :: words := row.toList | none
  guard (s ≤ 4)
  let [t] ← execute d (← tokenize words) [] | none
  return (⟨v.toNat,sortOf s⟩,t)

/-- Parse one arm separator, then precisely one row for each observed
variable. Row order follows the query's distinct variables. -/
inductive Payload (d : Dictionary) (vs : List Variable) :
    List (Array UInt64) → List (Substitution d.sig) → Prop where
  | nil : Payload d vs [] []
  | cons {bindings rest σ answers} :
      bindings.mapM (readBinding d) = some (vs.map fun v => (v,σ.image v)) →
      Payload d vs rest answers → Payload d vs (#[] :: bindings ++ rest) (σ :: answers)

def Decodes (p : Problem d.sig) (wire : Array (Array UInt64)) (answers : List (Substitution d.sig)) :=
  ∃ rows, wire.toList = #[1] :: rows ∧ Payload d p.variables.eraseDups rows answers

/-- The answer uses an out-of-range identifier and adds more than
`2^64 - bound` distinct variables to the query,
where `bound` is the least identifier above every variable of the query. -/
def Overflows (p : Problem d.sig) (σ : Substitution d.sig) : Prop :=
  ∃ ws : List Variable, ws.Nodup ∧
    UInt64.size - VariablePermutation.freshBound p.variables < ws.length ∧
    (∃ w ∈ ws, UInt64.size ≤ w.id) ∧
    ∀ w ∈ ws, ¬ p.Occurs w ∧ ∃ v, p.Occurs v ∧ (σ.image v).Occurs w

end TamarinAlgebra.TotalUnifyWire.Packet

namespace TamarinAlgebra.TableWire

def input (decls : Array UInt64) (nodes : Array (Array UInt64))
    (pairs observed : Array UInt64) :
    Option ((d : TotalUnifyWire.Dictionary) × List (Equation d.sig) × List (Term d.sig)) := do
  let ⟨d,ts⟩ ← TotalUnifyWire.graph decls nodes
  let rules ← TotalUnifyWire.equations ts pairs.toList
  let terms ← observed.toList.mapM fun id => ts[id.toNat]?
  return ⟨d,rules,terms⟩

end TamarinAlgebra.TableWire

namespace TamarinAlgebra.CheckedReductionWire
open TotalUnifyWire TotalUnifyWire.Packet

def Decodes (d : Dictionary) (reply : Array (Array UInt64)) (u : Term d.sig) : Prop :=
  ∃ words tokens, reply = #[#[1],words] ∧ tokenize words.toList = some tokens ∧ execute d tokens [] = some [u]

end TamarinAlgebra.CheckedReductionWire

namespace TamarinAlgebra.PackedConjunction

inductive Spine (α : Type) where
  | leaf (a : α)
  | nil
  | cons (head tail : Spine α)
  deriving Inhabited

variable {α β : Type} {s : Signature}

def Spine.Related (r : α → β → Prop) : Spine α → Spine β → Prop
  | .leaf a, .leaf b => r a b
  | .nil, .nil => True
  | .cons a as, .cons b bs => a.Related r b ∧ as.Related r bs
  | _, _ => False

def Spine.leaves : Spine α → List α
  | .leaf a => [a]
  | .nil => []
  | .cons a as => a.leaves ++ as.leaves

abbrev Rows := Array (Array UInt64)

-- Postorder nodes: [i] references an algebraic leaf, [] is nil, and
-- [a,as] is a cons whose tail must itself be a list. The two roots denote
-- the sequences of left and right sides of a conjunction.
private def readNode (limit : UInt64) (prior : Array (Spine UInt64)) (row : Array UInt64) :
    Option (Spine UInt64) := do
  match row.toList with
  | [] => return .nil
  | [i] => guard (i < limit); return .leaf i
  | [a,as] =>
    let head ← prior[a.toNat]?
    let tail ← prior[as.toNat]?
    if let .leaf _ := tail then none else return .cons head tail
  | _ => none

def input (nodes : Rows) (limit lhs rhs : UInt64) : Option (Spine UInt64 × Spine UInt64) := do
  let trees ← nodes.foldlM (fun prior row => return prior.push (← readNode limit prior row)) #[]
  let a ← trees[lhs.toNat]?
  let b ← trees[rhs.toNat]?
  return (a,b)

def emit (qs : List (UInt64 × UInt64)) : Rows := (#[1] :: qs.map (fun (i,j) => #[i,j])).toArray

/-- No branch may omit a coordinate or lose its variables. Interpret r as
equivalence of two instantiated leaves for unification, or of the
instantiated pattern and untouched subject for matching. -/
def Correct (kernel : Rows → UInt64 → UInt64 → UInt64 → Rows) : Prop :=
  ∀ ns n l r, match input ns n l r with
    | none => kernel ns n l r = #[#[0]]
    | some (a,b) =>
      (kernel ns n l r = #[#[2]] ∧ ∀ rel : UInt64 → UInt64 → Prop, ¬ a.Related rel b) ∨
      ∃ qs, kernel ns n l r = emit qs ∧ qs.map Prod.fst = a.leaves ∧ qs.map Prod.snd = b.leaves ∧
        ∀ rel : UInt64 → UInt64 → Prop, a.Related rel b ↔ ∀ q ∈ qs, rel q.1 q.2

end TamarinAlgebra.PackedConjunction
