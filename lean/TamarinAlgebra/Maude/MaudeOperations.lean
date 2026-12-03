import TamarinAlgebra.Match.MatchingConjunction
import TamarinAlgebra.Core.VariablePermutation
import TamarinAlgebra.Rewrite.Rewriting
import TamarinAlgebra.Spec.MaudeOperations

/-! Facts about the replies of the Maude commands defined in
`Spec/MaudeOperations.lean`: plain matching binds every pattern variable, a
Boolean match query is the emptiness of a complete answer, a canonical reducer
makes every sound variant reconstructible, and a variant generator gives the
finite variant property. -/
namespace TamarinAlgebra.MaudeOperations
open Rewriting
variable {sig : Signature}

/-- Plain match permits every pattern variable to bind. The restricted caller
can use the underlying matcher with a smaller list after freezing its context. -/
def patternVariables (p : Problem sig) : List Variable :=
  p.flatMap (fun e => e.lhs.variables)

@[simp] theorem mem_patternVariables (p : Problem sig) (v : Variable) :
    v ∈ patternVariables p ↔ Matching.Observed p v := by
  simp [patternVariables, Matching.Observed]

theorem plain_match {inputs} (m : Matching.VerifiedMatcher sig inputs) (p : Problem sig) (hp : inputs p) :
    Matching.Complete p (fun _ => True) (m.run p hp (patternVariables p)) := by
  have h := m.correct p hp (patternVariables p)
  have sameScope (σ : Substitution sig) :
      Matching.Scoped p (fun v => v ∈ patternVariables p) σ ↔ Matching.Scoped p (fun _ => True) σ := by
    simp [Matching.Scoped]
  exact ⟨fun σ hs => ⟨(h.sound σ hs).1, (sameScope σ).mp (h.sound σ hs).2⟩,
    fun ρ hm hr => h.covers ρ hm ((sameScope ρ).mpr hr)⟩

/-- A Boolean caller may stop after a witness. A negative answer has the same
exhaustiveness obligation as an empty complete enumeration. -/
theorem hasMatch_iff {inputs} (m : Matching.VerifiedMatcher sig inputs) (p : Problem sig)
    (hp : inputs p) (bindable : List Variable) :
    (m.run p hp bindable).isEmpty = false ↔
      ∃ σ, Matching.Matches p σ ∧ Matching.Scoped p (fun v => v ∈ bindable) σ := by
  simpa using (m.correct p hp bindable).nonempty_iff

theorem VariantReply.singleton_iff {R : Root sig} {q avoid} {a : Variant sig} :
    VariantReply R q avoid [a] ↔ CompleteVariants R q [a] ∧ a.Safe q avoid ∧ a.Reconstructible R q :=
  ⟨fun h => ⟨h.complete, h.safe a (by simp), h.reconstructible a (by simp)⟩,
    fun ⟨hc, hs, hr⟩ => ⟨hc, List.cons_ne_nil _ _, fun _ ha => List.mem_singleton.mp ha ▸ hs,
      fun _ ha => List.mem_singleton.mp ha ▸ hr⟩⟩

/-- Canonical reduction implies the local decoding obligation for every sound
row, including those returned by independently implemented variant searches. -/
theorem VariantReply.ofCanonical {R : Root sig} (r : VerifiedReducer R) {q avoid rows}
    (variablesNormal : Normalized R Substitution.identity)
    (hc : CompleteVariants R q rows) (hs : ∀ a ∈ rows, a.Safe q avoid) : VariantReply R q avoid rows := by
  have initial := aligned_map (fun t u => NormalForm R (Substitution.identity.apply t) u) q r.reduce
    (fun t _ => by simpa using (r.correct t).normalForm)
  obtain ⟨row, member, _⟩ := hc.2 .identity variablesNormal _ initial
  exact ⟨hc, List.ne_nil_of_mem member, hs, fun a ha =>
    Variant.reconstructible_of_unique (hc.1 a ha) (fun t _ _ _ hu hv =>
      ((r.correct (a.subst.apply t)).unique _ hu).trans ((r.correct (a.subst.apply t)).unique _ hv).symm)⟩

theorem VerifiedVariantGenerator.finiteVariantProperty {R : Root sig}
    (g : VerifiedVariantGenerator R) : FiniteVariantProperty R :=
  fun q => ⟨g.variants q [], (g.correct q []).complete⟩

end TamarinAlgebra.MaudeOperations
