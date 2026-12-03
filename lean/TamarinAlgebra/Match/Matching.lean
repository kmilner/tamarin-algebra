import TamarinAlgebra.Core.GroundTerms

/-! Directional matching modulo B. Equations here are (pattern, subject),
unlike Rust's ordinary `match_eqs` argument order. Subject terms are rigid:
substitution is applied only to the pattern, even when a variable identity
occurs on both sides. Coverage is exact agreement modulo B, not instantiation.
-/
namespace TamarinAlgebra.Matching
variable {sig : Signature}

def Observed (p : Problem sig) (v : Variable) : Prop :=
  ∃ e ∈ p, e.lhs.Occurs v

def Matches (p : Problem sig) (σ : Substitution sig) : Prop :=
  ∀ e ∈ p, EquivB (σ.apply e.lhs) e.rhs

/-- The caller chooses bindable variables. All other identities, including
context variables occurring in patterns, must remain untouched. -/
def Scoped (p : Problem sig) (bindable : Variable → Prop) (σ : Substitution sig) : Prop :=
  ∀ v, ¬ (Observed p v ∧ bindable v) → σ.image v = .var v

structure Complete (p : Problem sig) (bindable : Variable → Prop)
    (answers : List (Substitution sig)) : Prop where
  sound : ∀ σ ∈ answers, Matches p σ ∧ Scoped p bindable σ
  covers : ∀ ρ, Matches p ρ → Scoped p bindable ρ →
    ∃ σ ∈ answers, Substitution.AgreesOn (Observed p) ρ σ

/-- The sorted reference is the default. The Maude command contract fixes
the domain to all arity-correct conjunctions, including kind-level terms. -/
structure VerifiedMatcher (sig : Signature) (inputs : Problem sig → Prop := Problem.WellFormed) where
  run : (p : Problem sig) → inputs p → (bindable : List Variable) →
    List (Substitution sig)
  correct : ∀ p hp bindable, Complete p (fun v => v ∈ bindable) (run p hp bindable)

theorem matches_of_agrees {p : Problem sig} {σ ρ : Substitution sig}
    (hs : Matches p σ) (ha : Substitution.AgreesOn (Observed p) ρ σ) : Matches p ρ := by
  intro e he
  exact (e.lhs.subst_equiv ρ.image σ.image (fun v hv => ha v ⟨e, he, hv⟩)).trans (hs e he)

theorem empty_iff (p : Problem sig) (bindable : Variable → Prop) :
    Complete p bindable [] ↔ ¬ ∃ σ, Matches p σ ∧ Scoped p bindable σ := by
  constructor
  · intro h ⟨σ, hs, hc⟩
    obtain ⟨_, hm, _⟩ := h.covers σ hs hc
    exact List.not_mem_nil hm
  · intro h
    exact ⟨by simp, fun σ hs hc => False.elim (h ⟨σ, hs, hc⟩)⟩

end TamarinAlgebra.Matching
