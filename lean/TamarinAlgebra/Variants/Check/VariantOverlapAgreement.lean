import TamarinAlgebra.Variants.Check.VariantFrontier
import TamarinAlgebra.Core.GroundTerms
import TamarinAlgebra.Core.ACRepresentation
import TamarinAlgebra.Match.MatchingFree

namespace TamarinAlgebra.Rewriting.VariantOverlapAgreement
open RootNarrowing VariantJoin

variable {s : Signature} {I : Type}

/-- A value is determined on overlaps if agreement on corresponding inputs
forces agreement on the value. The two symbolic rows have independent
substitutions, even when the rows themselves are identical. -/
def Agrees (left right : I → Term s) (a b : Term s) : Prop :=
  ∀ σ τ : Substitution s, (∀ i, EquivB (σ.apply (left i)) (τ.apply (right i))) →
    EquivB (σ.apply a) (τ.apply b)

/-- An overlap checker can use any sufficient test for this implication.
The resulting certificate applies in every ambient rewrite theory. -/
theorem Agrees.compatible {R : Root s} {p q : State s I}
    (agree : Agrees p.input q.input (p.value ()) (q.value ())) : CompatibleValues R p q := by
  rintro _ _ _ _ _ _ ⟨σ,_,l⟩ ⟨τ,_,r⟩
  exact (l.values ()).trans ((agree σ τ (fun i => (l.inputs i).symm.trans (r.inputs i))).trans
    (r.values ()).symm)

/-- Build corresponding outputs using the input pairs, congruence of all
symbols, injectivity of free symbols, and independent changes of
representative modulo B. An observation may be projected or reused at any
depth of the derivation. -/
inductive FromInputs (left right : I → Term s) : Term s → Term s → Prop where
  | input (i : I) : FromInputs left right (left i) (right i)
  | atom (a : s.Atom) : FromInputs left right (.atom a) (.atom a)
  | free (f : s.FreeSym) (xs ys : Fin (s.arity f) → Term s)
      (children : ∀ i, FromInputs left right (xs i) (ys i)) :
      FromInputs left right (.free f xs) (.free f ys)
  | freeArg (f : s.FreeSym) (xs ys : Fin (s.arity f) → Term s) (i : Fin (s.arity f))
      (parent : FromInputs left right (.free f xs) (.free f ys)) : FromInputs left right (xs i) (ys i)
  | comm (f : s.CSym) {a b c d}
      (first : FromInputs left right a c) (second : FromInputs left right b d) :
      FromInputs left right (.comm f a b) (.comm f c d)
  | ac (f : s.ACSym) {a b c d}
      (first : FromInputs left right a c) (second : FromInputs left right b d) :
      FromInputs left right (.ac f a b) (.ac f c d)
  | basis {a a' b b'} (lhs : EquivB a a') (rhs : EquivB b b')
      (inner : FromInputs left right a' b') : FromInputs left right a b

variable {left right : I → Term s}

theorem FromInputs.agrees {a b} (h : FromInputs left right a b) : Agrees left right a b := by
  intro σ τ same
  induction h with
  | input i => exact same i
  | atom a => exact .refl _
  | free f _ _ _ ih => exact .free f _ _ ih
  | freeArg f _ _ i _ ih => exact (Matching.free_equiv_iff f _ _).mp ih i
  | comm f _ _ h₁ h₂ => exact .comm_congr f h₁ h₂
  | ac f _ _ h₁ h₂ => exact .ac_congr f h₁ h₂
  | basis ha hb _ ih => exact (ha.subst σ.image).trans (ih.trans (hb.subst τ.image).symm)

end TamarinAlgebra.Rewriting.VariantOverlapAgreement
