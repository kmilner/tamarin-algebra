import TamarinAlgebra.Core.Algebra
namespace TamarinAlgebra.Term
variable {s : Signature} [DecidableEq s.Atom] [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym]

/-- Structural identity for interning source operands, including every argument
of a free symbol. Equality modulo the theory is specified separately by EquivB.
This is the decision the compiled code runs (`syntaxEqK_eq`). -/
def syntaxEq : (x y : Term s) → Decidable (x = y)
  | .var x, .var y => decidable_of_iff (x = y) (by simp)
  | .atom x, .atom y => decidable_of_iff (x = y) (by simp)
  | .free f xs, .free g ys => by
    by_cases h : f = g
    · subst g
      letI checks (i : Fin (s.arity f)) := syntaxEq (xs i) (ys i)
      exact decidable_of_iff (∀ i, xs i = ys i) ⟨fun eq => congrArg _ (funext eq), fun eq => by cases eq; simp⟩
    · exact isFalse (fun eq => by cases eq; exact h rfl)
  | .comm f a b, .comm g c d | .ac f a b, .ac g c d => by
    letI := syntaxEq a c
    letI := syntaxEq b d
    exact decidable_of_iff (f = g ∧ a = c ∧ b = d) (by simp)
  | .var _, .atom _ | .var _, .free .. | .var _, .comm .. | .var _, .ac ..
  | .atom _, .var _ | .atom _, .free .. | .atom _, .comm .. | .atom _, .ac ..
  | .free .., .var _ | .free .., .atom _ | .free .., .comm .. | .free .., .ac ..
  | .comm .., .var _ | .comm .., .atom _ | .comm .., .free .. | .comm .., .ac ..
  | .ac .., .var _ | .ac .., .atom _ | .ac .., .free .. | .ac .., .comm .. =>
    isFalse (by intro eq; cases eq)
termination_by structural x => x

omit [DecidableEq s.Atom] [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] in
private theorem free_iff {f g : s.FreeSym} {xs : Fin (s.arity f) → Term s} {ys : Fin (s.arity g) → Term s} :
    (f = g ∧ ∀ i : Fin (s.arity f), ∃ h : i.val < s.arity g, xs i = ys ⟨i.val, h⟩) ↔
      Term.free f xs = Term.free g ys := by
  constructor
  · rintro ⟨rfl, same⟩
    exact congrArg _ (funext fun i => (same i).2)
  · intro eq
    cases eq
    exact ⟨rfl, fun i => ⟨i.isLt, rfl⟩⟩

/-- `syntaxEq` as the kernel evaluates it. The derived `DecidableEq Variable`
and the `subst` of the free case cast their positive answer along an equality
of data (`h ▸`), and the kernel reduces such a cast by checking the two sides
definitionally equal as they are written, before evaluating them: on
identifiers computed by different closures that check unfolds both sides in
step and can take exponential time. Here a variable is compared by its
identifier and its sort, two decisions without a cast, and the arguments of
two free applications are compared by position, without identifying the
symbols first. It is `syntaxEq` (`syntaxEqK_eq`), which the compiled code runs. -/
def syntaxEqK : (x y : Term s) → Decidable (x = y)
  | .var x, .var y => decidable_of_iff (x.id = y.id ∧ x.sort = y.sort) (by
      obtain ⟨_, _⟩ := x
      obtain ⟨_, _⟩ := y
      simp)
  | .atom x, .atom y => decidable_of_iff (x = y) (by simp)
  | .free f xs, .free g ys =>
    letI checks (i : Fin (s.arity f)) (h : i.val < s.arity g) := syntaxEqK (xs i) (ys ⟨i.val, h⟩)
    decidable_of_iff _ free_iff
  | .comm f a b, .comm g c d | .ac f a b, .ac g c d =>
    letI := syntaxEqK a c
    letI := syntaxEqK b d
    decidable_of_iff (f = g ∧ a = c ∧ b = d) (by simp)
  | .var _, .atom _ | .var _, .free .. | .var _, .comm .. | .var _, .ac ..
  | .atom _, .var _ | .atom _, .free .. | .atom _, .comm .. | .atom _, .ac ..
  | .free .., .var _ | .free .., .atom _ | .free .., .comm .. | .free .., .ac ..
  | .comm .., .var _ | .comm .., .atom _ | .comm .., .free .. | .comm .., .ac ..
  | .ac .., .var _ | .ac .., .atom _ | .ac .., .free .. | .ac .., .comm .. =>
    isFalse (by intro eq; cases eq)
termination_by structural x => x

@[csimp] theorem syntaxEqK_eq : @syntaxEqK = @syntaxEq := by
  funext s _ _ _ _ x y
  exact Subsingleton.elim _ _

instance : DecidableEq (Term s) := syntaxEqK

end TamarinAlgebra.Term
