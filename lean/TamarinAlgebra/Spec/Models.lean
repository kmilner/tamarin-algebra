import TamarinAlgebra.Spec.Algebra

/-!
# Models of B

A `Model` interprets every operator and name of a signature in a carrier so
that the C and AC operators satisfy their laws; `Model.eval` evaluates a term
under an assignment of the variables. `EquivB.eval_eq`: terms equal modulo B
have equal values in every model. A model is therefore a way to show that two
terms are not equal modulo B.

`Head` and `headModel` evaluate a term to its root operator, variable or name;
the class of tables of `Spec/SubtermTable.lean` is stated with them.
-/

namespace TamarinAlgebra

/-- Any algebra satisfying exactly the declared C/AC laws is a model of B.
Untyped models suffice to separate terms, including well-sorted terms. -/
structure Model (sig : Signature) where
  Carrier : Type
  atom : sig.Atom → Carrier
  free : (f : sig.FreeSym) → (Fin (sig.arity f) → Carrier) → Carrier
  comm : sig.CSym → Carrier → Carrier → Carrier
  ac : sig.ACSym → Carrier → Carrier → Carrier
  comm_swap : ∀ f a b, comm f a b = comm f b a
  ac_swap : ∀ f a b, ac f a b = ac f b a
  ac_assoc : ∀ f a b c, ac f (ac f a b) c = ac f a (ac f b c)

def Model.eval {sig : Signature} (m : Model sig) (env : Variable → m.Carrier) :
    Term sig → m.Carrier
  | .var v => env v
  | .atom a => m.atom a
  | .free f args => m.free f (fun i => m.eval env (args i))
  | .comm f a b => m.comm f (m.eval env a) (m.eval env b)
  | .ac f a b => m.ac f (m.eval env a) (m.eval env b)

theorem EquivB.eval_eq {sig : Signature} {a b : Term sig} (h : EquivB a b)
    (m : Model sig) (env : Variable → m.Carrier) : m.eval env a = m.eval env b := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ha hb => exact ha.trans hb
  | free f a b _ ih => simp only [Model.eval]; exact congrArg (m.free f) (funext ih)
  | comm_congr f _ _ ha hb => simp only [Model.eval, ha, hb]
  | ac_congr f _ _ ha hb => simp only [Model.eval, ha, hb]
  | comm_swap f a b => exact m.comm_swap f _ _
  | ac_swap f a b => exact m.ac_swap f _ _
  | ac_assoc f a b c => exact m.ac_assoc f _ _ _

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

end TamarinAlgebra
