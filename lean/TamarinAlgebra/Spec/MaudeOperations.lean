import TamarinAlgebra.Spec.Matching
import TamarinAlgebra.Spec.Variants

/-!
# The commands of a Maude module

What Tamarin asks Maude, as properties of a reply. The caller fixes the
signature and the oriented equations; every equation of the module is
executable and marked `[variant]`, so reduction and variants use one table.

* `CanonicalPresentation R`: the rewrite relation modulo B terminates, is
  confluent and keeps sorts.
* `ReductionReply R input value`: `value` is a normal form of `input`
  (`Rewriting.NormalForm`) and every other normal form is equal to it modulo B.
* `VariantReply R q avoid rows`: a nonempty complete family of variants of `q`
  (`Rewriting.CompleteVariants`) whose members are safe for `avoid` and
  reconstructible.
* `FiniteVariantProperty R`: every query has a finite complete family.

`Reference sig rules` is the whole-module target: a total unifier and matcher
modulo B on every arity-correct input (`VerifiedUnifier`,
`Matching.VerifiedMatcher`), and a reducer and a variant generator for the
table (`VerifiedReducer`, `VerifiedVariantGenerator`). No export is stated
through it; it says in one place what replacing Maude means.

One lemma: `CanonicalPresentation.normal_equivB`, two normal terms a term
reduces to are equal modulo B.
-/

namespace TamarinAlgebra.MaudeOperations
open Rewriting
variable {sig : Signature}

/-- Presentation properties required for arbitrary rewrite strategies on the
source terms. Pure B rearrangements do not count as steps for termination. -/
structure CanonicalPresentation (R : Root sig) : Prop where
  terminating : WellFounded (fun next current => StepModulo R current next)
  confluent : ∀ {t u v}, Reduces R t u → Reduces R t v →
    ∃ w, Reduces R u w ∧ Reduces R v w
  sortPreserving : ∀ {t u}, StepModulo R t u → ∀ k, HasSort t k → HasSort u k

/-- A reduction result usable independently of Maude's choice of rewrite
strategy. Reachability, irreducibility and preservation of sorts come from
NormalForm. All other reachable normal forms must agree modulo B. -/
structure ReductionReply (R : Root sig) (input value : Term sig) : Prop where
  normalForm : NormalForm R input value
  unique : ∀ other, NormalForm R input other → EquivB other value

/-- Total reference for a fixed presentation, including open terms. -/
structure VerifiedReducer (R : Root sig) where
  reduce : Term sig → Term sig
  correct : ∀ t, ReductionReply R t (reduce t)

/-- The algebraic family required of plain get variants on an explicitly
coherent presentation, together with Tamarin's
freshness and substitution-only decoding obligations for each returned row. -/
structure VariantReply (R : Root sig) (q : List (Term sig)) (avoid : List Variable)
    (rows : List (Variant sig)) : Prop where
  complete : CompleteVariants R q rows
  nonempty : rows ≠ []
  safe : ∀ a ∈ rows, a.Safe q avoid
  reconstructible : ∀ a ∈ rows, a.Reconstructible R q

/-- A finite complete family for every tuple is a property of a presentation.
It does not supply a search procedure or follow from finiteness of the table. -/
def FiniteVariantProperty (R : Root sig) : Prop :=
  ∀ q : List (Term sig), ∃ rows, CompleteVariants R q rows

structure VerifiedVariantGenerator (R : Root sig) where
  variants : List (Term sig) → List Variable → List (Variant sig)
  correct : ∀ q avoid, VariantReply R q avoid (variants q avoid)

/-- One target per emitted module. All arity-correct input trees are in scope, including
kind-level applications. Substitution images must still have their variable's
declared sort. Ordinary matching and unification see the operator axioms.
Reduction and variants see the same active table.
Constructing this bundle requires total functions on their stated domains. -/
structure Reference (sig : Signature) (rules : List (Equation sig)) where
  unify : VerifiedUnifier sig (fun _ => True)
  matchTerms : Matching.VerifiedMatcher sig (fun _ => True)
  reduce : VerifiedReducer (ruleRoot rules)
  variants : VerifiedVariantGenerator (ruleRoot rules)

/-- A lemma, not a definition: on a canonical presentation, two normal terms
that a term reduces to are equal modulo B. -/
theorem CanonicalPresentation.normal_equivB {R : Root sig} (c : CanonicalPresentation R)
    {t a b : Term sig} (h₁ : Reduces R t a) (h₂ : Reduces R t b) (ha : Normal R a) (hb : Normal R b) :
    EquivB a b :=
  let ⟨_, wa, wb⟩ := c.confluent h₁ h₂
  normal_join_equiv ha hb wa wb

end TamarinAlgebra.MaudeOperations
