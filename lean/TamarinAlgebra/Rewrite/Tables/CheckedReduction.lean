import TamarinAlgebra.Rewrite.ReductionHeight
import TamarinAlgebra.Core.FiniteOccurs
import TamarinAlgebra.Spec.Rewriting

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

/-! ## Failures that no depth changes

Diagnostics only: nothing the certifier runs reads these definitions. Each
`…Refuted` names a failure of the bounded function beside it that does not come
from its depth bound (the depth reaching zero), and the theorem after it says
the function then fails at every depth. A failure that does come from the depth
bound is not refuted. -/
namespace TamarinAlgebra.CheckedReduction
open MaudeOperations Rewriting
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
variable {rs : List (Equation s)}

/-- `choose` follows one path: at two depths it reaches the same endpoint, unless
one of them runs out first. -/
theorem choose_det {n : Nat} {t v : Term s} (h : choose rs n t = some v) (m : Nat) :
    choose rs m t = some v ∨ choose rs m t = none := by
  induction n generalizing m t with
  | zero => simp [choose] at h
  | succ n ih =>
    cases m with
    | zero => exact .inr rfl
    | succ m =>
      cases hs : next rs t with
      | nil =>
        simp only [choose, hs] at h ⊢
        exact .inl h
      | cons u us =>
        simp only [choose, hs] at h ⊢
        exact ih h m

/-- A path to an irreducible endpoint that differs from `result`, within depth `n`. -/
def agreesRefuted (rs : List (Equation s)) (result : Term s) : Nat → Term s → Bool
  | 0, _ => false
  | n+1, t => match next rs t with
    | [] => !ReferenceMatching.equal t result
    | u :: us => (u :: us).any (agreesRefuted rs result n)

theorem agrees_of_refuted {result : Term s} {n : Nat} {t : Term s} (h : agreesRefuted rs result n t)
    (m : Nat) : agrees rs result m t = false := by
  induction n generalizing m t with
  | zero => simp [agreesRefuted] at h
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases hs : next rs t with
      | nil =>
        simp only [agreesRefuted, hs, Bool.not_eq_true'] at h
        simp only [agrees, hs, h]
      | cons u us =>
        simp only [agreesRefuted, hs] at h
        simp only [agrees, hs]
        obtain ⟨c, mem, hc⟩ := List.any_eq_true.mp h
        exact List.all_eq_false.mpr ⟨c, mem, by simp [ih hc m]⟩

/-- A node of the search tree over its work allowance, within depth `n`. The
allowance is fixed by the caller, not by the depth. -/
def affordableRefuted (rs : List (Equation s)) : Nat → Nat → Term s → Bool
  | 0, _, _ => false
  | n+1, budget, t =>
    let heads := branching t
    if heads ≥ budget.log2 then true else
    let charge := ((List.range (heads+1)).map Nat.succ).prod * (FiniteOccurs.nodes t) * (rs.length+1)
    if charge > budget then true else
    let children := next rs t
    let per := (budget - charge) / children.length
    children.any (affordableRefuted rs n per)

theorem affordable_of_refuted {n budget : Nat} {t : Term s} (h : affordableRefuted rs n budget t)
    (m : Nat) : affordable rs m budget t = false := by
  induction n generalizing m budget t with
  | zero => simp [affordableRefuted] at h
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [affordableRefuted] at h
      simp only [affordable]
      split
      · rfl
      · rename_i heads
        simp only [heads, ↓reduceIte] at h
        split
        · rfl
        · rename_i over
          simp only [over, ↓reduceIte] at h
          obtain ⟨c, mem, hc⟩ := List.any_eq_true.mp h
          exact List.all_eq_false.mpr ⟨c, mem, by simp [ih hc m]⟩

/-- `run` fails at every depth: the endpoint of the chosen path has a sort the
term lacks, or another path ends elsewhere. -/
def runRefuted (rs : List (Equation s)) (fuel : Nat) (t : Term s) : Bool :=
  match choose rs fuel t with
  | none => false
  | some v => !sorts t v || agreesRefuted rs v fuel t

theorem run_of_refuted {n : Nat} {t : Term s} (h : runRefuted rs n t) (m : Nat) : run rs m t = none := by
  cases hc : choose rs n t with
  | none => simp [runRefuted, hc] at h
  | some v =>
    simp only [runRefuted, hc, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases choose_det hc m with same | out
    · simp only [run, same]
      rcases h with bad | other
      · simp [bad]
      · simp [agrees_of_refuted other m]
    · simp [run, out]

theorem run_det {n : Nat} {t u : Term s} (h : run rs n t = some u) (m : Nat) :
    run rs m t = some u ∨ run rs m t = none := by
  cases hc : choose rs n t with
  | none => simp [run, hc] at h
  | some v =>
    have hv : u = v := by
      simp only [run, hc] at h
      split at h
      · exact (Option.some.inj h).symm
      · cases h
    subst hv
    rcases choose_det hc m with same | out
    · simp only [run, same]
      split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inr (by simp [run, out])

end TamarinAlgebra.CheckedReduction
