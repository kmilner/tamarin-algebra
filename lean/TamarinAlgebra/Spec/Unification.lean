import TamarinAlgebra.Spec.Substitution

/-!
# Unification: what a correct answer is

A `Problem` is a list of `Equation`s, read as their conjunction;
`Problem.Occurs` holds of its variables. `Solves p σ`: `σ` makes the two sides
of every equation equal modulo B. A list of substitutions answers a problem
when it is a `CompleteSet`:

* `Sound`: every member solves the whole conjunction;
* `Covers`: every solution `ρ`, ground or not, is an instance of some member on
  all variables of the problem, with one `δ` for all of them
  (`Substitution.InstanceOn`).

Order, repetition and redundant members do not matter, and minimality is not
required. A complete empty list is a proof that there is no solution
(`complete_empty_iff`).

Two further conditions concern names rather than meaning. `DomainRestricted`:
a member moves only variables of the problem. `FreshFor p avoid σ`: no variable
the member introduces is one of the caller's `avoid`. `Outcome.CorrectIn`
packs the three; an interrupted enumeration (`Outcome.stopped`) promises only
soundness, so it never passes for a complete empty answer.
`AnswerSetEquivalent` and `OutputRefinement` say when another list of
substitutions represents the same answer.

`VerifiedUnifier` is the obligation of a total unifier on a domain of problems;
`MaudeOperations.Reference` (`Spec/MaudeOperations.lean`) asks for one on every
arity-correct problem. `Problem.variables` and `VariablePermutation.freshBound`
(the least identifier above a list of variables) are used by the wire
definitions.
-/

namespace TamarinAlgebra

structure Equation (sig : Signature) where
  lhs : Term sig
  rhs : Term sig

abbrev Problem (sig : Signature) := List (Equation sig)

namespace Problem
variable {sig : Signature}

def Occurs (p : Problem sig) (v : Variable) : Prop :=
  ∃ e ∈ p, e.lhs.Occurs v ∨ e.rhs.Occurs v

/-- Both sides are well-sorted individually. Incomparable sorts are a valid
unsatisfiable query, not malformed input. No transport-level TOP is needed. -/
def WellFormed (p : Problem sig) : Prop :=
  ∀ e ∈ p, (∃ s, HasSort e.lhs s) ∧ (∃ s, HasSort e.rhs s)

def Solves (p : Problem sig) (σ : Substitution sig) : Prop :=
  ∀ e ∈ p, EquivB (σ.apply e.lhs) (σ.apply e.rhs)

def Satisfiable (p : Problem sig) : Prop := ∃ σ, p.Solves σ

end Problem

/-- Every answer solves the whole conjunction with one substitution. -/
def Sound {sig : Signature} (p : Problem sig) (answers : List (Substitution sig)) : Prop :=
  ∀ σ ∈ answers, p.Solves σ

/-- Coverage includes nonground solutions, repeated variables, alien free
subterms, multiple AC/C symbols, and substitutions that narrow sorts.
The same δ must witness the factorization on ALL input variables. -/
def Covers {sig : Signature} (p : Problem sig) (answers : List (Substitution sig)) : Prop :=
  ∀ ρ : Substitution sig, p.Solves ρ →
    ∃ σ ∈ answers, Substitution.InstanceOn p.Occurs ρ σ

structure CompleteSet {sig : Signature} (p : Problem sig)
    (answers : List (Substitution sig)) : Prop where
  sound : Sound p answers
  covers : Covers p answers

/-- A complete empty result is exactly a proof of unsatisfiability. -/
theorem complete_empty_iff {sig : Signature} (p : Problem sig) :
    CompleteSet p [] ↔ ¬ p.Satisfiable := by
  constructor
  · intro h ⟨ρ, hρ⟩
    obtain ⟨σ, hσ, _⟩ := h.covers ρ hρ
    exact List.not_mem_nil hσ
  · intro h
    constructor
    · intro σ hσ; exact False.elim (List.not_mem_nil hσ)
    · intro ρ hρ; exact False.elim (h ⟨ρ, hρ⟩)

/-- Output substitutions leave variables outside the query untouched. -/
def DomainRestricted {sig : Signature} (p : Problem sig) (σ : Substitution sig) : Prop :=
  ∀ v, ¬ p.Occurs v → σ.image v = .var v

/-- Auxiliary variables avoid a finite caller-supplied context. Input variables
may remain in ranges. Witness identities in different answers are scoped
independently; callers must freshen each answer before applying it. -/
def FreshFor {sig : Signature} (p : Problem sig) (avoid : List Variable)
    (σ : Substitution sig) : Prop :=
  ∀ v, p.Occurs v → ∀ w, (σ.image v).Occurs w → ¬ p.Occurs w → w ∉ avoid

/-- The eventual pure reference solver must inhabit this structure using a
terminating Lean definition and proofs. No inhabitant is postulated here.
The semantic signature is generic; an implementation may require additional
decidable-equality/finite-signature data when constructing this structure.
The default domain is the sorted milestone. The whole-module contract also
admits kind-level application trees. Enumeration order belongs to the adapter. -/
structure VerifiedUnifier (sig : Signature) (inputs : Problem sig → Prop := Problem.WellFormed) where
  solve : (p : Problem sig) → inputs p → List Variable → List (Substitution sig)
  correct : ∀ p hp avoid, CompleteSet p (solve p hp avoid)
  domain : ∀ p hp avoid σ, σ ∈ solve p hp avoid → DomainRestricted p σ
  fresh : ∀ p hp avoid σ, σ ∈ solve p hp avoid → FreshFor p avoid σ

inductive StopReason where
  | cancelled | resourceLimit | unsupported | invalidInput | internalError
  deriving DecidableEq, Repr

/-- An interrupted enumeration is never encoded as a complete empty list.
Partial answers can be retained, but cannot establish absence of solutions. -/
inductive Outcome (sig : Signature) where
  | complete : List (Substitution sig) → Outcome sig
  | stopped : StopReason → List (Substitution sig) → Outcome sig

def Outcome.Correct {sig : Signature} (p : Problem sig) : Outcome sig → Prop
  | .complete answers => CompleteSet p answers
  | .stopped _ partialAnswers => Sound p partialAnswers

/-- Returned ordinary substitutions, including partial results. -/
def Outcome.answers {sig : Signature} : Outcome sig → List (Substitution sig)
  | .complete answers | .stopped _ answers => answers

/-- Runtime safety additionally requires noninterference with caller variables
outside the query and freshness of auxiliary variables. `Correct` alone does
not imply these: even the empty query admits mathematically complete answer
sets that bind arbitrary unrelated variables. These are ordinary substitution
semantics, not an implicit conversion to Rust's fresh-range substitutions. -/
structure Outcome.CorrectIn {sig : Signature} (p : Problem sig)
    (avoid : List Variable) (result : Outcome sig) : Prop where
  mathematical : result.Correct p
  domain : ∀ σ ∈ result.answers, DomainRestricted p σ
  fresh : ∀ σ ∈ result.answers, FreshFor p avoid σ

/-- The caller's finite variable context is part of the decoded request.
The adapter must include every live caller variable that auxiliaries must
avoid. Input variables need not be added: `FreshFor` already distinguishes
them from auxiliaries. -/
structure Request (sig : Signature) where
  problem : Problem sig
  avoid : List Variable

/-- Equality of answer-set denotations on all input variables using a shared
instantiation per answer. This is the obligation for a representation adapter,
including conversion to/from Rust's branch-local fresh-range representation.
The decoded substitutions must reflect actual caller-side witness freshening;
simply reinterpreting ordinary range variables as fresh does not suffice. -/
def AnswerSetEquivalent {sig : Signature} (p : Problem sig)
    (semantic represented : List (Substitution sig)) : Prop :=
  ∀ ρ, (∃ σ ∈ semantic, Substitution.InstanceOn p.Occurs ρ σ) ↔
    (∃ σ ∈ represented, Substitution.InstanceOn p.Occurs ρ σ)

/-- A representation boundary must preserve denotation, domain, and freshness.
No inhabitant for the Rust encoder/decoder is assumed. In particular ordinary
`{x ↦ f(y)}` may require explicit identity/renaming bindings for input `y`
when represented with fresh range variables. -/
structure OutputRefinement {sig : Signature} (request : Request sig)
    (semantic represented : List (Substitution sig)) : Prop where
  equivalent : AnswerSetEquivalent request.problem semantic represented
  domain : ∀ σ ∈ represented, DomainRestricted request.problem σ
  fresh : ∀ σ ∈ represented, FreshFor request.problem request.avoid σ

namespace Problem
variable {sig : Signature}

def variables (p : Problem sig) : List Variable :=
  p.flatMap fun e => e.lhs.variables ++ e.rhs.variables

end Problem

namespace VariablePermutation

/-- A fresh starting ID above every listed variable. This uses mathematical
Nat IDs; a fixed-width ABI must separately check allocation overflow. -/
def freshBound : List Variable → Nat
  | [] => 0
  | v :: vs => max (v.id + 1) (freshBound vs)

end VariablePermutation
end TamarinAlgebra
