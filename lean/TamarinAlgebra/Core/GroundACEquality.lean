import TamarinAlgebra.AC.System.FlatAC

namespace TamarinAlgebra

inductive Head (sig : Signature) where
  | var (v : Variable)
  | atom (a : sig.Atom)
  | free (f : sig.FreeSym)
  | comm (f : sig.CSym)
  | ac (f : sig.ACSym)

def headModel (sig : Signature) : Model sig where
  Carrier := Head sig
  atom := Head.atom
  free := fun f _ => .free f
  comm := fun f _ _ => .comm f
  ac := fun f _ _ => .ac f
  comm_swap := by intros; rfl
  ac_swap := by intros; rfl
  ac_assoc := by intros; rfl

/-- B never changes a term's outer constructor, even through transitive
sequences of equations in subterms. Useful for matching and branch joins. -/
theorem EquivB.head_eq {sig : Signature} {a b : Term sig} (h : EquivB a b) :
    (headModel sig).eval Head.var a = (headModel sig).eval Head.var b :=
  h.eval_eq _ _

end TamarinAlgebra
