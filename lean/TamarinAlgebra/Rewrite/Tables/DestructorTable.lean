import TamarinAlgebra.Rewrite.Tables.ConstantDefinitions
import TamarinAlgebra.Rewrite.RootNormalForms
import TamarinAlgebra.Rewrite.Tables.CheckedReduction

/-! Constructor-pattern destructor tables. Each defined free head returns a
subterm at a common position reached through free heads. Proper patterns
may contain repeated variables and constructor C/AC symbols. -/
namespace TamarinAlgebra.DestructorTable
open Rewriting
variable {s : Signature}

def atPath (t : Term s) : List Nat → Option (Term s)
  | [] => some t
  | i :: p => match t with
    | .free f xs => if h : i < s.arity f then atPath (xs ⟨i,h⟩) p else none
    | _ => none

def paths : Term s → List (List Nat)
  | .free f xs => [] :: (List.finRange (s.arity f)).flatMap fun i => (paths (xs i)).map (i.val :: ·)
  | _ => [[]]

theorem path_mem {p : List Nat} {a b : Term s} (h : atPath a p = some b) : p ∈ paths a := by
  induction p generalizing a with
  | nil => cases a <;> simp [paths]
  | cons i p ih =>
    cases a <;> simp only [atPath] at h <;> try contradiction
    split at h <;> try contradiction
    next hi =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨⟨i,hi⟩,List.mem_finRange _,List.mem_map.mpr ⟨p,ih h,rfl⟩⟩)

theorem apply_path (σ : Substitution s) {a b : Term s} {p}
    (h : atPath a p = some b) : atPath (σ.apply a) p = some (σ.apply b) := by
  induction p generalizing a with
  | nil => simpa [atPath] using congrArg (Option.map σ.apply) h
  | cons i p ih =>
    cases a <;> simp only [atPath] at h <;> try contradiction
    split at h <;> try contradiction
    next hi => simpa [Substitution.apply,Term.subst,atPath,hi] using ih h

theorem path_congr {a b x y : Term s} {p} (h : EquivB a b)
    (l : atPath a p = some x) (r : atPath b p = some y) : EquivB x y := by
  induction p generalizing a b with
  | nil => simp_all [atPath]
  | cons i p ih =>
    cases a <;> simp only [atPath] at l <;> try contradiction
    obtain ⟨ys,rfl,kids⟩ := free_equiv_view h
    split at l <;> try contradiction
    next hi => exact ih (kids ⟨i,hi⟩) l (by simpa [atPath,hi] using r)

variable [DecidableEq s.FreeSym]

def inert (rs : Problem s) : Term s → Bool
  | .free f xs => (ConstantDefinitions.entry rs f).isNone && (List.finRange _).all fun i => inert rs (xs i)
  | .ac _ a b | .comm _ a b => inert rs a && inert rs b
  | _ => true

variable [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

def accepts (rs : Problem s) : Bool := rs.all fun r =>
  (match r.lhs with
   | .free _ xs => (List.finRange _).all fun i => inert rs (xs i)
   | _ => false) &&
  (paths r.lhs).any fun p => !p.isEmpty && rs.all fun q =>
    ConstantDefinitions.freeHead q.lhs != ConstantDefinitions.freeHead r.lhs || atPath q.lhs p == some q.rhs

variable {rs : Problem s}

def contract (rs : Problem s) (t : Term s) : Term s :=
  (ReferenceReduction.roots rs t).head?.getD t

def fold (rs : Problem s) : Term s → Term s
  | .var v => .var v
  | .atom a => .atom a
  | .free f xs => contract rs (.free f (fun i => fold rs (xs i)))
  | .comm f a b => .comm f (fold rs a) (fold rs b)
  | .ac f a b => .ac f (fold rs a) (fold rs b)

end TamarinAlgebra.DestructorTable
