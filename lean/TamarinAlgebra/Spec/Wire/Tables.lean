import TamarinAlgebra.Spec.MaudeOperations
import TamarinAlgebra.Spec.SignatureExtension
import TamarinAlgebra.Spec.Wire.Packets

/-!
# Tables, sessions and the variant check

* `TableAmbient`: the signature of a table joined with every name a caller may
  use (`sig`, `atoms`), and the table's rules and terms lifted into it
  (`liftRules`, `liftTerm`). Statements about tables are made there.
* `CertifiedTableWire.Certified`: what an accepted certificate asserts of a
  table: range restricted, a canonical presentation, the finite variant
  property.
* `CertifyVerdict`: the reply of the certifier: `accepted`, `rejected` (at every
  budget) or `outOfBudget`.
* `SessionWire`: how the further rows of a call on a certified table are read
  (the rows of the table are reused as they are, other names are ambient) and
  how a reply term is read (`Decodes`). `SessionReductionWire.input` and
  `SessionVariantCheckWire.input` read the arguments of the reduction and
  variant check exports; `SessionReductionWire.Answer` is what a reduction
  reply means.
* `VariantCheckWire`: how a proposed family is read (`bindings`, `assign`).
  The replies the check may give are in `Spec/Wire/VariantDecision.lean`.
-/

namespace TamarinAlgebra.TableAmbient
open TotalUnifyWire SignatureExtension Rewriting

abbrev atoms : Signature where
  FreeSym := Empty
  CSym := Empty
  ACSym := Empty
  Atom := Nat × SortId
  arity := Empty.elim
  inputSort := fun f => nomatch f
  outputSort := Empty.elim
  cSort := Empty.elim
  acSort := Empty.elim
  atomSort := Prod.snd

abbrev sig (d : Dictionary) := joined d.sig atoms

variable {d : Dictionary}

def liftTerm (t : Term d.sig) : Term (sig d) := embed atoms t

def liftRules (rs : Problem d.sig) : Problem (sig d) := query atoms rs

end TamarinAlgebra.TableAmbient

namespace TamarinAlgebra.CertifiedTableWire

def Certified {d : TotalUnifyWire.Dictionary} (rs : Problem d.sig) : Prop :=
  ReferenceReduction.Bound (TableAmbient.liftRules rs) ∧
  MaudeOperations.CanonicalPresentation (Rewriting.ruleRoot (TableAmbient.liftRules rs)) ∧
  MaudeOperations.FiniteVariantProperty (Rewriting.ruleRoot (TableAmbient.liftRules rs))

end TamarinAlgebra.CertifiedTableWire

namespace TamarinAlgebra

/-- The reply of the certifier (`tamarin_theory_certify`, `Api.certify`). In C
it is the `uint8_t` of the constructor's index: 0 `rejected`, 1 `accepted`,
2 `outOfBudget`.

* `accepted`: the table is certified (`theoryCertify_sound`), and it is
  accepted at every larger budget (`theoryCertify_mono`).
* `rejected`: the certifier refuses the table for a reason no budget removes:
  no budget accepts it, and every larger budget rejects it
  (`theoryCertify_rejected`, `theoryCertify_rejected_mono`); a smaller one may
  run out instead. This does not say that the table is not certified, only
  that this certifier does not certify it. It is the reply to a packet that
  does not decode.
* `outOfBudget`: the certifier ran out of the work the budget gives it before
  it could accept. It claims nothing: a larger budget may accept the table,
  reject it or run out again. -/
inductive CertifyVerdict where
  | rejected
  | accepted
  | outOfBudget
  deriving DecidableEq, Repr

end TamarinAlgebra

namespace TamarinAlgebra.VariantCheckWire
open TotalUnifyWire Rewriting MaudeOperations

def bindings {s : Signature} (p : Problem s) : Option (List (Variable × Term s)) :=
  p.mapM fun e =>
    match e.lhs with
    | .var v => if e.rhs.checkSort v.sort then some (v,e.rhs) else none
    | _ => none

theorem bindings_sorted {s : Signature} {p : Problem s} {bs : List (Variable × Term s)}
    (h : bindings p = some bs) : ∀ v t, (v,t) ∈ bs → HasSort t v.sort := by
  intro v t member
  obtain ⟨e,_,made⟩ := VariantCertificate.mapM_some_source _ h (v,t) member
  split at made
  · split at made
    · next ok =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj made)
      exact Term.checkSort_sound _ _ ok
    · contradiction
  · contradiction

/-- The substitution of one proposed variant. Every listed image must have
the sort of its variable. The first binding of a repeated variable is used. -/
def assign {s : Signature} (p : Problem s) : Option (Substitution s) :=
  match h : bindings p with
  | none => none
  | some bs => some (Substitution.fromBindings bs (bindings_sorted h))

end TamarinAlgebra.VariantCheckWire

namespace TamarinAlgebra.SessionWire
open TotalUnifyWire TableAmbient SignatureExtension Rewriting MaudeOperations
variable (d : Dictionary)

/-- A table name when the table mentions it, an ambient name otherwise. -/
def name (id : UInt64) (s : SortId) : (sig d).Atom :=
  if h : (id,s) ∈ d.atoms then .inl ⟨(id,s),h⟩ else .inr (id.toNat,s)

def leaf (k id arg : UInt64) : Option (Term (sig d)) := do
  guard (arg ≤ 4)
  if k == 0 then return .var ⟨id.toNat,sortOf arg⟩
  if k == 1 then return .atom (name d id (sortOf arg))
  none

def symbol (ds : List Whole.Decl) (k id : UInt64) : Option (Symbol ds k) :=
  if h : (decl ds k id).isSome then some ⟨id,h⟩ else none

def app (k id : UInt64) (children : List (Term (sig d))) : Option (Term (sig d)) := do
  if k == 2 then
    let f ← symbol d.decls 2 id
    if h : children.length = d.sig.arity f then
      return .free (.inl f) fun i => children.get ⟨i.val,h.symm ▸ i.isLt⟩
    else none
  else if k == 3 then
    let f ← symbol d.decls 3 id
    let [l,r] := children | none
    return .comm (.inl f) l r
  else if k == 4 then
    let f ← symbol d.decls 4 id
    let l :: r :: rs := children | none
    return .ac (.inl f) l (ACRepresentation.fold (.inl f) r rs)
  else none

variable {d}

/-- The term of a node index: a lifted table term, or a term of a further row. -/
def fetch (base : Array (Term d.sig)) (more : Array (Term (sig d))) (i : Nat) :
    Option (Term (sig d)) :=
  if h : i < base.size then some (liftTerm base[i]) else more[i - base.size]?

def node (base : Array (Term d.sig)) (more : Array (Term (sig d))) (row : Array UInt64) :
    Option (Term (sig d)) := do
  let k :: id :: tail := row.toList | none
  if k ≤ 1 then
    let [arg] := tail | none
    leaf d k id arg
  else
    app d k id (← tail.mapM (fun (i : UInt64) => fetch base more i.toNat))

/-- The terms of the further rows, in order. -/
def extend (base : Array (Term d.sig)) (extra : Array (Array UInt64)) :
    Option (Array (Term (sig d))) :=
  extra.foldlM (fun acc r => do return acc.push (← node base acc r)) #[]

/-- Pairs of node indices, read as equations. -/
def pairs (base : Array (Term d.sig)) (more : Array (Term (sig d))) :
    List UInt64 → Option (Problem (sig d))
  | [] => some []
  | i :: j :: rest => do
    return ⟨← fetch base more i.toNat,← fetch base more j.toNat⟩ :: (← pairs base more rest)
  | [_] => none

variable (d)

/-- The reader of a reply: the stack machine of the ordinary packets, with
the leaves and applications of this module. -/
def step (stack : List (Term (sig d))) (t : Token) : Option (List (Term (sig d))) := do
  if t.kind ≤ 1 then return (← leaf d t.kind t.id t.arg) :: stack
  let n := t.arg.toNat
  guard (n ≤ stack.length)
  return (← app d t.kind t.id ((stack.take n).reverse)) :: stack.drop n

def execute (code : List Token) (stack : List (Term (sig d))) := code.foldlM (step d) stack

/-- A reply with status 1 whose words the reader turns into `u`. -/
def Decodes (reply : Array (Array UInt64)) (u : Term (sig d)) : Prop :=
  ∃ words tokens, reply = #[#[1],words] ∧ Packet.tokenize words.toList = some tokens ∧
    execute d tokens [] = some [u]

end TamarinAlgebra.SessionWire

namespace TamarinAlgebra.SessionReductionWire
open TotalUnifyWire TableAmbient SessionWire Rewriting MaudeOperations

def input (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (root : UInt64) :
    Option ((d : Dictionary) × Problem d.sig × Term (sig d)) := do
  let ⟨d,ts⟩ ← graph ds ns
  let rules ← equations ts es.toList
  let more ← extend ts extra
  let t ← fetch ts more root.toNat
  return ⟨d,rules,t⟩

/-- The reply decodes to the unique normal form of the term that the further
rows denote, under the lifted rules of the table. -/
def Answer (d : Dictionary) (rs : Problem d.sig) (t : Term (sig d)) (wire : Array (Array UInt64)) :
    Prop :=
  ∃ u, Decodes d wire u ∧ ReductionReply (ruleRoot (liftRules rs)) t u

end TamarinAlgebra.SessionReductionWire

namespace TamarinAlgebra.SessionVariantCheckWire
open TotalUnifyWire TableAmbient SessionWire Rewriting MaudeOperations

def input (ds : Array UInt64) (ns : Array (Array UInt64)) (es : Array UInt64)
    (extra : Array (Array UInt64)) (observed : Array UInt64) (family : Array (Array UInt64)) :
    Option ((d : Dictionary) × Problem d.sig × List (Term (sig d)) × List (Substitution (sig d))) := do
  let ⟨d,ts⟩ ← graph ds ns
  let rules ← equations ts es.toList
  let more ← extend ts extra
  let terms ← observed.toList.mapM fun id => fetch ts more id.toNat
  let members ← family.toList.mapM fun row =>
    (pairs ts more row.toList).bind VariantCheckWire.assign
  return ⟨d,rules,terms,members⟩

end TamarinAlgebra.SessionVariantCheckWire
