import TamarinAlgebra.Maude.MaudeOperations
import TamarinAlgebra.Unify.Mixed.MixedUnification
import TamarinAlgebra.Theory.Pairing.PairingRewriting
import TamarinAlgebra.Variants.StableVariants
import TamarinAlgebra.Variants.Narrowing.NarrowingFrontier

namespace TamarinAlgebra.MaudeOperations
open Rewriting
variable {s : Signature}

/-- Constructor, exclusion and staged normalization proofs which establish a
stable representative for every component all implement this reply contract. -/
theorem stableTuple (rules : List (Equation s))
    (apps : ∀ r ∈ rules, ConstructorVariants.Application r.lhs)
    (q : List (Term s)) (n : Term s → Term s)
    (cert : ∀ t ∈ q, StableVariants.Representative (ruleRoot rules) t (n t))
    (avoid : List Variable) :
    VariantReply (ruleRoot rules) q avoid [⟨.identity, q.map n⟩] :=
  VariantReply.singleton_iff.mpr (StableVariants.tuple rules apps q n cert avoid)

private theorem emptyStable (t : Term s) : StableVariants.Stable (ruleRoot []) t :=
  StableVariants.constructors [] (by simp) t (fun _ _ hm => List.not_mem_nil hm)

/-- With no active equations, every free/C/AC term is already a normal form
modulo B. This also applies to kind-level application trees. -/
def emptyReducer (s : Signature) : VerifiedReducer (ruleRoot (sig := s) []) where
  reduce := id
  correct t := by
    have vars := (ConstructorVariants.constructor_normal (sig := s) [] (by simp)).1
    have hn : Normal (ruleRoot []) t := by simpa using emptyStable t .identity vars
    exact ⟨⟨.basis (.refl _), hn, fun _ h => h⟩, fun _ nf => (normal_reduces_equiv nf.1 hn).symm⟩

def emptyVariants (s : Signature) : VerifiedVariantGenerator (ruleRoot (sig := s) []) where
  variants q _ := [⟨.identity, q⟩]
  correct q avoid := by
    simpa using stableTuple [] (by simp) q id
      (fun t _ => StableVariants.stableRepresentative (emptyStable t)) avoid

end TamarinAlgebra.MaudeOperations
