import TamarinAlgebra.Rewrite.ReductionHeight
import TamarinAlgebra.Core.FiniteOccurs
import TamarinAlgebra.Spec.Rewriting
import TamarinAlgebra.Core.Work

/-! Check every reachable normal endpoint before accepting a reduction on an
uncertified table. Fuel bounds rewrite depth; exhausting it yields no answer. -/
namespace TamarinAlgebra.CheckedReduction
open MaudeOperations Rewriting
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- Every variable on a rule's right side must be supplied by matching its left side. -/
def rangeBound (rs : List (Equation s)) : Bool :=
  rs.all fun r =>
    let supplied := r.lhs.variables
    r.rhs.variables.all fun v => supplied.contains v

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem rangeBound_iff (rs : List (Equation s)) : rangeBound rs ↔ ReferenceReduction.Bound rs := by
  simp [rangeBound,ReferenceReduction.Bound,Term.mem_variables]

private def next (rs : List (Equation s)) (t : Term s) := ReferenceReduction.successors rs t

-- Charge the branching heads before constructing any successor list. The
-- charge dates from successor lists built by splitting operands; it remains a
-- conservative bound for the bag matcher that builds them now.
private def branching : Term s → Nat
  | .atom _ | .var _ => 0
  | .free _ xs => (List.ofFn (fun i => branching (xs i))).sum
  | .comm _ a b | .ac _ a b => branching a + branching b + 1

/-- Preflight the actual search tree. Fuel bounds depth. A separate work
allowance is split among siblings, so the traversals following this check
cannot multiply that allowance at every level. Larger callers can supply a
larger allowance without changing the semantics of a successful reduction. -/
def affordable (rs : List (Equation s)) : Nat → Nat → Term s → Bool
  | 0, _, _ => false
  | n+1, budget, t =>
    let heads := branching t
    if heads ≥ budget.log2 then false else
    let charge := ((List.range (heads+1)).map Nat.succ).prod * (FiniteOccurs.nodes t) * (rs.length+1)
    if charge > budget then false else
    let children := next rs t
    let per := (budget - charge) / children.length
    children.all (affordable rs n per)

/-- Search one path for a reachable normal form. The second traversal below
checks that all other paths terminate with the same value modulo B. -/
def choose (rs : List (Equation s)) : Nat → Term s → Option (Term s)
  | 0, _ => none
  | n+1, t => match next rs t with
    | [] => some t
    | u :: _ => choose rs n u

def agrees (rs : List (Equation s)) (result : Term s) : Nat → Term s → Bool
  | 0, _ => false
  | n+1, t => match next rs t with
    | [] => ReferenceMatching.equal t result
    | u :: us => (u :: us).all (agrees rs result n)

def sorts (a b : Term s) : Bool :=
  [SortId.pub,.fresh,.msg,.node,.nat].all fun k => !a.checkSort k || b.checkSort k

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
theorem sorts_iff (a b : Term s) : sorts a b ↔ ∀ k, HasSort a k → HasSort b k := by
  simp only [sorts,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h k ha
    have mem : k ∈ [SortId.pub,.fresh,.msg,.node,.nat] := by cases k <;> decide
    exact Term.checkSort_sound _ _ ((h k mem).resolve_left (by simp [Term.checkSort_complete ha]))
  · intro h k _
    cases ha : a.checkSort k with
    | false => exact .inl rfl
    | true => exact .inr (Term.checkSort_complete (h k (Term.checkSort_sound _ _ ha)))

def run (rs : List (Equation s)) (fuel : Nat) (t : Term s) : Option (Term s) :=
  match choose rs fuel t with
  | none => none
  | some v => if sorts t v && agrees rs v fuel t then some v else none

variable {rs : List (Equation s)} (bound : ReferenceReduction.Bound rs)
include bound
private theorem edge {a u : Term s} (hu : u ∈ next rs a) : StepModulo (ruleRoot rs) a u :=
  (ReferenceReduction.exactSteps rs bound ..).mp ⟨_,hu,.refl _⟩

private theorem normal {t : Term s} (st : next rs t = []) : Normal (ruleRoot rs) t := by
  intro u hu
  obtain ⟨v,hv,_⟩ := (ReferenceReduction.exactSteps rs bound ..).mpr hu
  rw [show ReferenceReduction.successors rs t = [] from st] at hv
  exact List.not_mem_nil hv

theorem chosen (n : Nat) (t u : Term s) (h : choose rs n t = some u) :
    Reduces (ruleRoot rs) t u ∧ Normal (ruleRoot rs) u := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    cases hs : next rs t with
    | nil =>
      simp [choose,hs] at h
      subst u
      exact ⟨.basis (.refl _),normal bound hs⟩
    | cons a as =>
      have ⟨path,nf⟩ := ih a (by simpa [choose,hs] using h)
      exact ⟨.trans (.step (edge bound (by simp [hs] : a ∈ next rs t))) path,nf⟩

/-- Two genuinely different, reachable normal forms of the original input. -/
def Conflicting (rules : Problem s) (t : Term s) : Prop :=
  ∃ a b, NormalForm (ruleRoot rules) t a ∧ NormalForm (ruleRoot rules) t b ∧ ¬ EquivB a b

/-- A finite stage must decide a bounded tree when every reachable irreducible
endpoint preserves the sorts of its source. This condition is local to the query. -/
def Settled (rules : Problem s) (depth : Nat) (t : Term s) : Prop :=
  Within rules depth t ∧ ∀ u, Reduces (ruleRoot rules) t u → Normal (ruleRoot rules) u →
    ∀ k, HasSort t k → HasSort u k

private def differentLeaf (rules : Problem s) (source expected : Term s) : Nat → Term s → Bool
  | 0,_ => false
  | k+1,t => match next rules t with
    | [] => sorts source t && !ReferenceMatching.equal expected t
    | cs => cs.any (differentLeaf rules source expected k)

/-- Only a second irreducible endpoint witnesses disagreement. Exhausting a
branch, encountering a cycle, or rejecting a sort cannot establish it. -/
def ambiguous (rules : Problem s) (fuel : Nat) (t : Term s) : Bool :=
  match choose rules fuel t with
  | none => false
  | some v => sorts t v && differentLeaf rules t v fuel t

private theorem differentLeaf_sound (source expected : Term s) (k : Nat) (t : Term s)
    (hit : differentLeaf rs source expected k t) :
    ∃ u, Reduces (ruleRoot rs) t u ∧ Normal (ruleRoot rs) u ∧
      (∀ sort, HasSort source sort → HasSort u sort) ∧ ¬ EquivB expected u := by
  induction k generalizing t with
  | zero => contradiction
  | succ k ih =>
    cases children : next rs t with
    | nil =>
      obtain ⟨safe,diff⟩ := Bool.and_eq_true_iff.mp (by simpa [differentLeaf,children] using hit :
        sorts source t && !ReferenceMatching.equal expected t)
      exact ⟨t,.basis (.refl _),normal bound children,(sorts_iff ..).mp safe,
        fun h => by simp [(ReferenceMatching.equal_iff ..).mpr h] at diff⟩
    | cons a as =>
      obtain ⟨c,mem,seen⟩ := List.any_eq_true.mp (by simpa only [differentLeaf,children] using hit :
        (a :: as).any (differentLeaf rs source expected k))
      obtain ⟨u,path,out⟩ := ih c seen
      exact ⟨u,(Reduces.step (edge bound (children ▸ mem))).trans path,out⟩

theorem ambiguous_sound (fuel : Nat) (t : Term s) (hit : ambiguous rs fuel t) : Conflicting rs t := by
  cases branch : choose rs fuel t with
  | none => simp [ambiguous,branch] at hit
  | some v =>
    obtain ⟨safe,diff⟩ := Bool.and_eq_true_iff.mp (by simpa only [ambiguous,branch] using hit :
      sorts t v && differentLeaf rs t v fuel t)
    obtain ⟨path,irreducible⟩ := chosen bound fuel t v branch
    obtain ⟨u,reach,nf,sorts,ne⟩ := differentLeaf_sound bound t v fuel t diff
    exact ⟨v,u,⟨path,irreducible,(sorts_iff ..).mp safe⟩,⟨reach,nf,sorts⟩,ne⟩

private theorem chooses_of_within (n : Nat) (t : Term s) (tree : Within rs n t) :
    ∃ u, choose rs n t = some u := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    cases children : next rs t with
    | nil => exact ⟨t,by simp [choose,children]⟩
    | cons a as =>
      obtain ⟨u,h⟩ := ih a (tree a (edge bound (by simp [children] : a ∈ next rs t)))
      exact ⟨u,by simp [choose,children,h]⟩

/-- A depth that bounds every rewrite path is enough for the outermost path. -/
theorem choose_of_within (n : Nat) (t : Term s) (tree : Within rs n t) :
    ∃ u, choose rs n t = some u := chooses_of_within bound n t tree

theorem settled_of_height (canonical : CanonicalPresentation (ruleRoot rs)) (n : Nat) (t : Term s)
    (enough : ReductionHeight.height bound canonical.terminating t < n) : Settled rs n t := by
  refine ⟨?_,fun _ path _ k ht => ?_⟩
  · induction n generalizing t with
    | zero => omega
    | succ n ih =>
      intro u st
      exact ih u (by have := ReductionHeight.step bound canonical.terminating st; omega)
  · exact RootNarrowing.reduction_invariant (fun u => HasSort u k)
      (fun h e => Term.checkSort_sound _ _ ((SortClash.check_equiv e k) ▸ Term.checkSort_complete h))
      (fun h st => canonical.sortPreserving st k h) path ht

private theorem first {a b : Term s} (path : Reduces (ruleRoot rs) a b) :
    EquivB a b ∨ ∃ u ∈ next rs a, Reduces (ruleRoot rs) u b := by
  rcases RootNarrowing.firstStep path with same | ⟨u,step,tail⟩
  · exact .inl same
  · obtain ⟨v,hv,eq⟩ := (ReferenceReduction.exactSteps rs bound a u).mpr step
    exact .inr ⟨v,hv,(Reduces.basis eq).trans tail⟩

/-- Every reachable normal endpoint agrees with the checked target, even if
other terms of the active presentation have different normal forms. -/
theorem agrees_sound (v : Term s) (n : Nat) (t u : Term s) (h : agrees rs v n t)
    (red : Reduces (ruleRoot rs) t u) (nf : Normal (ruleRoot rs) u) : EquivB u v := by
  induction n generalizing t with
  | zero => contradiction
  | succ n ih =>
    cases hs : next rs t with
    | nil =>
      have eq := normal_reduces_equiv red (normal bound hs)
      exact eq.symm.trans ((ReferenceMatching.equal_iff ..).mp (by simpa [agrees,hs] using h))
    | cons a as =>
      have checkedChildren : ∀ c ∈ next rs t, agrees rs v n c := by
        simpa [agrees,hs,List.all_eq_true] using h
      rcases first bound red with eq|⟨u',hm,rest⟩
      · exact False.elim (((normal_equiv _ eq).mpr nf) a (edge bound (by simp [hs] : a ∈ next rs t)))
      · exact ih _ (checkedChildren _ hm) rest

theorem correct {t u : Term s} {n} (h : run rs n t = some u) :
    ReductionReply (ruleRoot rs) t u := by
  cases hc : choose rs n t with
  | none => simp [run,hc] at h
  | some v =>
    by_cases hv : sorts t v && agrees rs v n t
    · obtain ⟨safe,others⟩ := Bool.and_eq_true_iff.mp hv
      simp [run,hc,safe,others] at h
      subst u
      have ⟨path,nf⟩ := chosen bound n t v hc
      exact ⟨⟨path,nf,(sorts_iff ..).mp safe⟩,fun u hu => agrees_sound bound _ _ _ _ others hu.1 hu.2.1⟩
    · simp only [run,hc] at h
      split at h <;> contradiction

end TamarinAlgebra.CheckedReduction

/-! ## Counted copies for the certifier

`chooseWork`, `agreesWork` and `runWork` compute `choose`, `agrees` and `run`
at the same depth and charge a work counter (`Work`) at each term they visit,
`visitCost`: the bound that `affordable` charges for computing its successors.
Their values are those of the plain functions, so `correct` applies to them.
The certifier runs these copies; the depth it gives them comes from a weight
that the rules decrease, so that it bounds every path, and the counter is the
only limit. -/
namespace TamarinAlgebra.CheckedReduction
open MaudeOperations Rewriting
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- The work charged for visiting `t`: a bound on computing its successors. -/
def visitCost (rs : List (Equation s)) (t : Term s) : Nat :=
  ((List.range (branching t + 1)).map Nat.succ).prod * FiniteOccurs.nodes t * (rs.length + 1)

/-- `choose`, charging `visitCost` at each term it visits. -/
def chooseWork (rs : List (Equation s)) : (n : Nat) → (t : Term s) →
    Work {o : Option (Term s) // o = choose rs n t}
  | 0, _ => pure ⟨none, rfl⟩
  | n+1, t => do
    Work.charge (visitCost rs t)
    match h : next rs t with
    | [] => pure ⟨some t, by simp [choose, h]⟩
    | u :: _ =>
      let ⟨o, e⟩ ← chooseWork rs n u
      pure ⟨o, by simp [choose, h, e]⟩

/-- `agrees`, charging `visitCost` at each term it visits. -/
def agreesWork (rs : List (Equation s)) (result : Term s) : (n : Nat) → (t : Term s) →
    Work {b : Bool // b = agrees rs result n t}
  | 0, _ => pure ⟨false, rfl⟩
  | n+1, t => do
    Work.charge (visitCost rs t)
    match h : next rs t with
    | [] => pure ⟨ReferenceMatching.equal t result, by simp [agrees, h]⟩
    | u :: us =>
      let ⟨b, e⟩ ← Work.allEq (u :: us) (agreesWork rs result n)
      pure ⟨b, by simp [agrees, h, e]⟩

/-- `run`, charging `visitCost` at each term it visits. -/
def runWork (rs : List (Equation s)) (fuel : Nat) (t : Term s) : Work {o : Option (Term s) // o = run rs fuel t} := do
  let ⟨c, e⟩ ← chooseWork rs fuel t
  match c, e with
  | none, e => pure ⟨none, by simp [run, ← e]⟩
  | some v, e =>
    if safe : sorts t v then
      let ⟨b, e'⟩ ← agreesWork rs v fuel t
      pure ⟨if b then some v else none, by simp [run, ← e, safe, ← e']⟩
    else pure ⟨none, by simp [run, ← e, safe]⟩

end TamarinAlgebra.CheckedReduction
