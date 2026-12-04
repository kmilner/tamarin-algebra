import TamarinAlgebra.Spec.Unification

/-!
# Rewriting modulo B

A theory supplies a root relation (`Root`); for a finite table of rules it is
`ruleRoot`: an instance of the left side of a rule rewrites to the same
instance of its right side, one substitution per application.

* `Step`: one rewrite at any position. `StepModulo`: a step between
  rearrangements modulo B. A rearrangement alone is no step.
* `Normal`: no `StepModulo` applies. `Reduces`: the reflexive, transitive and
  congruent closure of `StepModulo` and `EquivB`.
* `NormalForm root input result`: `input` reduces to `result`, `result` is
  normal and has every sort `input` has.
* `Normalized`: a substitution whose images are all normal.

Two definitions used by the statements about reduction:
`ReferenceReduction.Bound` (range restriction: every variable of a right side
occurs in its left side) and `CheckedReduction.Within rules n t` (every rewrite
path from `t` has fewer than `n` steps).

Supplying rules grants no termination, confluence or finite variant property;
where a statement needs them it says so (`Spec/MaudeOperations.lean`).
-/

namespace TamarinAlgebra.Rewriting
variable {sig : Signature}

/-- Positional correspondence, including equal lengths and repeated entries. -/
def Aligned {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ Aligned r as bs
  | _, _ => False

abbrev Root (sig : Signature) := Term sig → Term sig → Prop

/-- Declarative finite rule tables; rule variables are bound locally to an
application, independently of the variables of the term being rewritten. -/
def ruleRoot (rules : List (Equation sig)) : Root sig := fun a b =>
  ∃ r ∈ rules, ∃ σ : Substitution sig, a = σ.apply r.lhs ∧ b = σ.apply r.rhs

/-- One genuine rewrite, at any depth. B rearrangement is separate so an
identity B step does not make every term count as reducible. -/
inductive Step (root : Root sig) : Term sig → Term sig → Prop where
  | root {a b} : root a b → Step root a b
  | free (f : sig.FreeSym) (args : Fin (sig.arity f) → Term sig)
      (i : Fin (sig.arity f)) {u} : Step root (args i) u →
      Step root (.free f args) (.free f (fun j => if j = i then u else args j))
  | comm_left (f : sig.CSym) {a b} (c) : Step root a b → Step root (.comm f a c) (.comm f b c)
  | comm_right (f : sig.CSym) (c) {a b} : Step root a b → Step root (.comm f c a) (.comm f c b)
  | ac_left (f : sig.ACSym) {a b} (c) : Step root a b → Step root (.ac f a c) (.ac f b c)
  | ac_right (f : sig.ACSym) (c) {a b} : Step root a b → Step root (.ac f c a) (.ac f c b)

/-- A rewrite may be exposed by reassociation or commutation anywhere. -/
def StepModulo (root : Root sig) (a b : Term sig) : Prop :=
  ∃ a' b', EquivB a a' ∧ Step root a' b' ∧ EquivB b' b

def Normal (root : Root sig) (t : Term sig) : Prop := ∀ u, ¬ StepModulo root t u

inductive Reduces (root : Root sig) : Term sig → Term sig → Prop where
  | basis {a b} : EquivB a b → Reduces root a b
  | step {a b} : StepModulo root a b → Reduces root a b
  | trans {a b c} : Reduces root a b → Reduces root b c → Reduces root a c
  | free (f : sig.FreeSym) (a b : Fin (sig.arity f) → Term sig)
      (h : ∀ i, Reduces root (a i) (b i)) : Reduces root (.free f a) (.free f b)
  | comm (f : sig.CSym) {a b c d} : Reduces root a c → Reduces root b d →
      Reduces root (.comm f a b) (.comm f c d)
  | ac (f : sig.ACSym) {a b c d} : Reduces root a c → Reduces root b d →
      Reduces root (.ac f a b) (.ac f c d)

/-- The reference semantics imposes no algorithm or canonical B ordering. -/
def NormalForm (root : Root sig) (input result : Term sig) : Prop :=
  Reduces root input result ∧ Normal root result ∧
    ∀ s, HasSort input s → HasSort result s

def Normalized (root : Root sig) (σ : Substitution sig) : Prop :=
  ∀ v, Normal root (σ.image v)

end TamarinAlgebra.Rewriting

namespace TamarinAlgebra.ReferenceReduction
open Rewriting
variable {s : Signature}

def Bound (rules : List (Equation s)) : Prop :=
  ∀ r ∈ rules, ∀ v, r.rhs.Occurs v → r.lhs.Occurs v

end TamarinAlgebra.ReferenceReduction

namespace TamarinAlgebra.CheckedReduction
open Rewriting
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
variable {rs : List (Equation s)} (bound : ReferenceReduction.Bound rs)
include bound

/-- Every rewrite path from this input has strictly fewer than the given
number of genuine steps. This uses the semantic relation modulo C/AC. -/
def Within (rules : Problem s) : Nat → Term s → Prop
  | 0,_ => False
  | n+1,t => ∀ u, StepModulo (ruleRoot rules) t u → Within rules n u

end TamarinAlgebra.CheckedReduction
