import TamarinAlgebra.Spec.MaudeOperations
import TamarinAlgebra.Spec.VariantCheck

/-!
# The replies of the variant check

`VariantCheckWire.Decision rules q family reply`: how the variant check, as a
function `reply` of the depth and the work limit, may answer on a proposed
`family` for the observations `q`, when the rules are a canonical presentation.
Status 1 only for a closed family (`Spec/VariantCheck.lean`). Status 2 with a
reason: 1 the member at `index` is not normal, 2 no member subsumes the
normalized query, 3 the member at `index` does not fold, 4 the table is not
range restricted or a left side is a variable. Status 3 only when a term of
`Demand` has a rewrite path at least as long as the depth
(`CheckedReduction.Within`) or a nonzero work limit is below `Charge`. On a range-restricted table, every representable
depth covering all demanded paths suffices without a work limit. A finite
mathematical bound need not fit in a word.
-/

namespace TamarinAlgebra.VariantCheckWire
open Rewriting MaudeOperations VariantCertificate

/-- The replies of a checker on one table, query and family, as a function
of the depth and the work limit. -/
structure Decision {s : Signature} (rules : List (Equation s)) (q : List (Term s))
    (family : List (Substitution s)) (reply : UInt64 → UInt64 → Array (Array UInt64)) : Prop where
  closed : ∀ fuel work, CanonicalPresentation (ruleRoot rules) → reply fuel work = #[#[1]] →
    Closed (ruleRoot rules) q family
  accepts : ReferenceReduction.Bound rules → CanonicalPresentation (ruleRoot rules) →
    ∀ fuel : UInt64, (∀ t, Demand (ruleRoot rules) q family t →
      CheckedReduction.Within rules fuel.toNat t) → reply fuel 0 ≠ #[#[3]] ∧
      (Closed (ruleRoot rules) q family → reply fuel 0 = #[#[1]])
  exhausts : ∀ fuel work, CanonicalPresentation (ruleRoot rules) → reply fuel work = #[#[3]] →
    (∃ t, Demand (ruleRoot rules) q family t ∧ ¬CheckedReduction.Within rules fuel.toNat t) ∨
      (work ≠ 0 ∧ Overcharged (ruleRoot rules) q family work.toNat)
  rejects : ∀ fuel work reason index, CanonicalPresentation (ruleRoot rules) →
    reply fuel work = #[#[2,reason,index]] → ∃ i : Nat, index = UInt64.ofNat i ∧
      ((reason = 1 ∧ ∃ σ, family[i]? = some σ ∧ ¬NormalMember (ruleRoot rules) q σ) ∨
        (reason = 2 ∧ ¬Starts (ruleRoot rules) q family) ∨
        (reason = 3 ∧ ∃ σ, family[i]? = some σ ∧ ¬Folds (ruleRoot rules) q family σ) ∨
        (reason = 4 ∧ ¬(ReferenceReduction.Bound rules ∧ ∀ r ∈ rules, ∀ v, r.lhs ≠ .var v)))

end TamarinAlgebra.VariantCheckWire
