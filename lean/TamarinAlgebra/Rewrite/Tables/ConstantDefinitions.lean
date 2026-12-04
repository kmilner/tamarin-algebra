import TamarinAlgebra.Rewrite.SymbolWeight
import TamarinAlgebra.Unify.Mixed.MixedReconstruction
import TamarinAlgebra.Wire.WholeProblem

/-! A finite table may define any number of nullary free symbols using ground
constructor terms. Multiple definitions of a symbol may differ by C or AC.
Expanding every occurrence gives a common reduct for arbitrary rewrite paths,
including paths through kind-level terms and contexts rearranged modulo B. -/
namespace TamarinAlgebra.ConstantDefinitions
open Rewriting
variable {s : Signature} [DecidableEq s.FreeSym]

/-- Ground constructor terms contain no variable and no free symbol defined
at the root of any left-hand side. This describes syntax in the caller's
signature without choosing a representative equation. -/
def GroundConstructor (rs : Problem s) : Term s → Prop
  | .var _ => False
  | .atom _ => True
  | .free f xs => (∀ r ∈ rs, ∀ args, r.lhs ≠ .free f args) ∧ ∀ i, GroundConstructor rs (xs i)
  | .comm _ a b | .ac _ a b => GroundConstructor rs a ∧ GroundConstructor rs b

def freeHead : Term s → Option s.FreeSym
  | .free f _ => some f
  | _ => none

def entry (rs : Problem s) (f : s.FreeSym) : Option (Equation s) :=
  rs.find? fun r => freeHead r.lhs == some f

/-- A ground constructor expression may contain free, C and AC symbols;
none of its free symbols may have a definition in this table. -/
def constructorTerm (rs : Problem s) : Term s → Bool
  | .var _ => false
  | .atom _ => true
  | .free f xs => (entry rs f).isNone && (List.finRange _).all fun i => constructorTerm rs (xs i)
  | .comm _ a b | .ac _ a b => constructorTerm rs a && constructorTerm rs b

variable [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- Shared symbol IDs let the existing verified canonical-tree comparison
test duplicate definitions without enumerating AC matches. -/
private def names {α : Type} [DecidableEq α] (terms : List (Term s)) (pick : Term s → Option α) :
    WholeProblem.Names α :=
  let symbols := terms.filterMap pick
  ⟨fun x => UInt64.ofNat (symbols.idxOf x), fun id => symbols[id.toNat]?⟩

private def codec (a b : Term s) : WholeProblem.Codec s :=
  let ts := MixedUnification.subterms a ++ MixedUnification.subterms b
  ⟨names ts (fun | .var v => some v | _ => none),names ts (fun | .atom n => some n | _ => none),
    names ts freeHead,names ts (fun | .comm f .. => some f | _ => none),
    names ts (fun | .ac f .. => some f | _ => none)⟩

private def live (c : WholeProblem.Codec s) (t : Term s) : Decidable (WholeProblem.Live c t) :=
  match t with
  | .var _ | .atom _ => inferInstanceAs (Decidable (_ = _))
  | .free f xs =>
    letI _child (i : Fin (s.arity f)) := live c (xs i)
    inferInstanceAs (Decidable (_ ∧ ∀ _, _))
  | .comm _ a b | .ac _ a b =>
    letI := live c a
    letI := live c b
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def agree (a b : Term s) : Bool :=
  if a == b then true else
    let c := codec a b
    if @decide _ (live c a) && @decide _ (live c b) then WholeProblem.key c a == WholeProblem.key c b
    else ReferenceMatching.equal a b

private def row (rs : Problem s) (r : Equation s) : Bool :=
  match r.lhs with
  | .free f _ => s.arity f == 0 && constructorTerm rs r.rhs &&
      (entry rs f).any (fun chosen => agree r.rhs chosen.rhs)
  | _ => false

def accepts (rs : Problem s) : Bool := rs.all (row rs)

def expand (rs : Problem s) : Term s → Term s
  | .var v => .var v
  | .atom a => .atom a
  | .free f xs => match entry rs f with
    | some r => r.rhs
    | none => .free f (fun i => expand rs (xs i))
  | .comm f a b => .comm f (expand rs a) (expand rs b)
  | .ac f a b => .ac f (expand rs a) (expand rs b)

end TamarinAlgebra.ConstantDefinitions
