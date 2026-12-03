import TamarinAlgebra.Rewrite.ReferenceReduction

/-! Core Maude narrows with the equations present in its table. Make the
one-remainder rule explicit for each AC-headed equation. These derived rules
preserve every contextual rewrite, including on kind-level terms. -/
namespace TamarinAlgebra.ACEquationExtensions
open Rewriting ACSubproductReduction ConstructorVariants ContextualReduction
variable {s : Signature}

def remainder (f : s.ACSym) (r : Equation s) : Variable :=
  ⟨VariablePermutation.freshBound (r.lhs.variables ++ r.rhs.variables),s.acSort f⟩

def extended (rules : List (Equation s)) : List (Equation s) :=
  rules ++ rules.filterMap fun r => match head r.lhs with
    | .ac f => some (pattern f (remainder f r) r true)
    | _ => none

private theorem cases_mem {rules : List (Equation s)} {r : Equation s} (h : r ∈ extended rules) :
    r ∈ rules ∨ ∃ p ∈ rules, ∃ f, head p.lhs = .ac f ∧ r = pattern f (remainder f p) p true := by
  rcases List.mem_append.mp h with base|extra
  · exact .inl base
  · obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp extra
    split at eq
    · next f hd => exact .inr ⟨p,hp,f,hd,(Option.some.inj eq).symm⟩
    · contradiction

theorem bound {rules : List (Equation s)} (base : ReferenceReduction.Bound rules) :
    ReferenceReduction.Bound (extended rules) := by
  intro r hr v hv
  rcases cases_mem hr with old|⟨p,hp,_,_,rfl⟩
  · exact base r old v hv
  · exact hv.imp (base p hp v) id

private theorem step_lift {R S : Root s} (root : ∀ a b, R a b → Step S a b) {a b} (st : Step R a b) :
    Step S a b := by
  induction st with
  | root h => exact root _ _ h
  | free f xs i _ ih => exact .free f xs i ih
  | comm_left f t _ ih => exact .comm_left f t ih
  | comm_right f t _ ih => exact .comm_right f t ih
  | ac_left f t _ ih => exact .ac_left f t ih
  | ac_right f t _ ih => exact .ac_right f t ih

theorem steps (rules : List (Equation s)) (a b : Term s) :
    Step (ruleRoot (extended rules)) a b ↔ Step (ruleRoot rules) a b := by
  constructor
  · apply step_lift
    rintro _ _ ⟨r,hr,σ,rfl,rfl⟩
    rcases cases_mem hr with old|⟨p,hp,f,_,rfl⟩
    · exact .root ⟨r,old,σ,rfl,rfl⟩
    · exact .ac_left f _ (.root ⟨p,hp,σ,rfl,rfl⟩)
  · apply step_lift
    rintro _ _ ⟨r,hr,σ,rfl,rfl⟩
    exact .root ⟨r,List.mem_append_left _ hr,σ,rfl,rfl⟩

theorem modulo (rules : List (Equation s)) (a b : Term s) :
    StepModulo (ruleRoot (extended rules)) a b ↔ StepModulo (ruleRoot rules) a b := by
  simp only [StepModulo,steps]

end TamarinAlgebra.ACEquationExtensions
