import TamarinAlgebra.Core.Unification
import TamarinAlgebra.Core.Models

namespace TamarinAlgebra.FlatAC

variable {sig : Signature}

/-- A nonempty list denotes a right-associated AC product of rigid atoms.
The empty case is a sentinel; executable callers must reject it. -/
def term (f : sig.ACSym) : List sig.Atom → Term sig
  | [] => .var ⟨0, .msg⟩
  | [a] => .atom a
  | a :: b :: xs => .ac f (.atom a) (term f (b :: xs))

theorem perm_equiv (f : sig.ACSym) {xs ys : List sig.Atom} (h : xs.Perm ys) :
    EquivB (term f xs) (term f ys) := by
  induction h with
  | nil => exact .refl _
  | @cons a xs ys h ih =>
    cases xs with
    | nil => have hy : ys = [] := (List.Perm.nil_eq h).symm; subst ys; exact .refl _
    | cons x xs =>
      cases ys with
      | nil => cases List.Perm.nil_eq h.symm
      | cons y ys => exact .ac_congr f (.refl _) ih
  | swap a b xs =>
    cases xs with
    | nil => exact .ac_swap f _ _
    | cons x xs =>
      exact .trans (.symm (.ac_assoc f _ _ _))
        (.trans (.ac_congr f (.ac_swap f _ _) (.refl _)) (.ac_assoc f _ _ _))
  | trans _ _ ha hb => exact .trans ha hb

abbrev atomCountModel [DecidableEq sig.Atom] (a : sig.Atom) : Model sig where
  Carrier := Nat
  atom := fun b => if b = a then 1 else 0
  free := fun _ _ => 0
  comm := fun _ x y => x + y
  ac := fun _ x y => x + y
  comm_swap := fun _ => Nat.add_comm
  ac_swap := fun _ => Nat.add_comm
  ac_assoc := fun _ => Nat.add_assoc

theorem count_eval [DecidableEq sig.Atom] (f : sig.ACSym) (a : sig.Atom)
    (xs : List sig.Atom) :
    (atomCountModel a).eval (fun _ => 0) (term f xs) = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [term, Model.eval, atomCountModel, List.count_cons, BEq.beq]
    | cons y ys =>
      simp only [term, Model.eval] at ih ⊢
      rw [ih]
      simp [List.count_cons, BEq.beq, Nat.add_comm]

theorem equiv_perm [DecidableEq sig.Atom] (f : sig.ACSym)
    {xs ys : List sig.Atom} (h : EquivB (term f xs) (term f ys)) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  have he := h.eval_eq (atomCountModel a) (fun _ => 0)
  simpa only [count_eval] using he

theorem equiv_iff_perm [DecidableEq sig.Atom] (f : sig.ACSym) (xs ys : List sig.Atom) :
    EquivB (term f xs) (term f ys) ↔ xs.Perm ys :=
  ⟨equiv_perm f, perm_equiv f⟩

end TamarinAlgebra.FlatAC
