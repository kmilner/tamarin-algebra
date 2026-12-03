import TamarinAlgebra.Spec.Algebra

/-!
# Substitutions

A `Substitution` maps every variable to a term of a sort at or below the
variable's own (`sorted`) and is the identity outside a finite list of
variables (`support`, `outside`). `apply` instantiates a term; `identity` and
`compose` are what their names say.

Two relations on substitutions carry the coverage clauses below, relative to a
set of observed variables:

* `AgreesOn observed ρ σ`: equal images modulo B on every observed variable;
* `InstanceOn observed ρ σ`: some `δ` with `ρ(x) =B δ(σ(x))` for every observed
  `x`, one `δ` for all of them.

`fromBindings` builds a substitution from a list of bindings, as the decoders
of `Spec/Wire/` do; `lookupBinding_sorted` and `lookupBinding_outside` are the
facts its fields need.
-/

namespace TamarinAlgebra

/-- A finite-support, sort-respecting simultaneous substitution.
`support` is a finite upper bound, not a required canonical domain.
Identity bindings and unused support entries have no semantic significance.
No acyclicity/idempotence restriction is imposed on *candidate* substitutions:
completeness must cover all finite, sorted substitutions that solve the query.
Terms themselves are finite trees, not rational trees. -/
structure Substitution (sig : Signature) where
  image : Variable → Term sig
  support : List Variable
  outside : ∀ v, v ∉ support → image v = .var v
  sorted : ∀ v, HasSort (image v) v.sort

namespace Substitution
variable {sig : Signature}

def apply (σ : Substitution sig) (t : Term sig) : Term sig := t.subst σ.image

def identity : Substitution sig where
  image := Term.var
  support := []
  outside := by intros; rfl
  sorted := HasSort.var

/-- `compose δ σ` means first σ, then δ. -/
def compose (δ σ : Substitution sig) : Substitution sig where
  image := fun v => δ.apply (σ.image v)
  support := σ.support ++ δ.support
  outside := by
    intro v h
    have hσ : v ∉ σ.support := fun hv => h (List.mem_append_left _ hv)
    have hδ : v ∉ δ.support := fun hv => h (List.mem_append_right _ hv)
    simp only [apply, σ.outside v hσ, Term.subst, δ.outside v hδ]
  sorted := fun v => (σ.sorted v).subst δ.image δ.sorted

/-- Equality of answers is semantic and only on observable input variables. -/
def AgreesOn (observed : Variable → Prop) (σ τ : Substitution sig) : Prop :=
  ∀ v, observed v → EquivB (σ.image v) (τ.image v)

/-- `InstanceOn observed specific general`: one *shared*, sorted finite
substitution instantiates the general answer on every observed variable.
Allowing a different instantiation per variable would be unsound. -/
def InstanceOn (observed : Variable → Prop)
    (specific general : Substitution sig) : Prop :=
  ∃ δ : Substitution sig, AgreesOn observed specific (compose δ general)

def lookupBinding : List (Variable × Term sig) → Variable → Term sig
  | [], v => .var v
  | (w, t) :: rest, v => if v = w then t else lookupBinding rest v

theorem lookupBinding_outside (bindings : List (Variable × Term sig)) (v : Variable)
    (hv : v ∉ bindings.map Prod.fst) : lookupBinding bindings v = .var v := by
  induction bindings with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨w, t⟩ := entry
    have hn : v ≠ w := by intro h; exact hv (by simp [h])
    have hr : v ∉ rest.map Prod.fst := fun h => hv (by simp [h])
    simp only [lookupBinding, ite_eq_right hn, ih hr]

theorem lookupBinding_sorted (bindings : List (Variable × Term sig))
    (hs : ∀ v t, (v, t) ∈ bindings → HasSort t v.sort) (v : Variable) :
    HasSort (lookupBinding bindings v) v.sort := by
  induction bindings with
  | nil => exact .var v
  | cons entry rest ih =>
    obtain ⟨w, t⟩ := entry
    unfold lookupBinding
    split
    · next he => subst v; exact hs w t (by simp)
    · exact ih (fun u t h => hs u t (List.mem_cons_of_mem _ h))

def fromBindings (bindings : List (Variable × Term sig))
    (hs : ∀ v t, (v, t) ∈ bindings → HasSort t v.sort) : Substitution sig where
  image := lookupBinding bindings
  support := bindings.map Prod.fst
  outside := lookupBinding_outside bindings
  sorted := lookupBinding_sorted bindings hs

end Substitution
end TamarinAlgebra
