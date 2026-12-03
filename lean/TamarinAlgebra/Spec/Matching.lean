import TamarinAlgebra.Spec.Unification

/-!
# Matching: what a correct answer is

Directional matching modulo B. An equation of a matching problem is read as
(pattern, subject): a substitution is applied to the pattern only, and the
subject stays rigid even where a variable occurs on both sides (`Matches`). The
caller says which pattern variables may be bound; every other variable,
including a frozen variable of a pattern, keeps itself (`Scoped`).

`Complete p bindable answers`: every answer matches and is scoped, and every
scoped match agrees modulo B with some answer on the pattern variables
(`Observed`, `Substitution.AgreesOn`). Coverage is agreement, not
instantiation. `empty_iff`: a complete empty list says that no scoped match
exists. `VerifiedMatcher` is the obligation of a total matcher.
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

theorem empty_iff (p : Problem sig) (bindable : Variable → Prop) :
    Complete p bindable [] ↔ ¬ ∃ σ, Matches p σ ∧ Scoped p bindable σ := by
  constructor
  · intro h ⟨σ, hs, hc⟩
    obtain ⟨_, hm, _⟩ := h.covers σ hs hc
    exact List.not_mem_nil hm
  · intro h
    exact ⟨by simp, fun σ hs hc => False.elim (h ⟨σ, hs, hc⟩)⟩

end TamarinAlgebra.Matching
