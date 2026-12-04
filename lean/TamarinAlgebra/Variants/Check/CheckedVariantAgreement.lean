import TamarinAlgebra.Variants.Check.VariantOverlapAgreement
import TamarinAlgebra.Match.ReferenceMatching

/-! Establish overlap agreement directly when corresponding inputs determine
both outputs through free projections and congruence. -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting Rewriting.VariantOverlapAgreement
variable {s : Signature} {I : Type} {l r : I → Term s}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

private abbrev Derived (l r : I → Term s) :=
  {e : Equation s // FromInputs l r e.lhs e.rhs}

private def project (fuel : Nat) (a b : Term s) (known : FromInputs l r a b) : List (Derived l r) :=
  let here : Derived l r := ⟨⟨a,b⟩,known⟩
  match fuel, a, b with
  | n+1, .free f x, .free g y =>
    if eq : f = g then by
      subst g
      exact here :: (List.finRange (s.arity f)).flatMap (fun i =>
        project n (x i) (y i) (.freeArg f x y i known))
    else [here]
  | _, _, _ => [here]

private def failure (p : Prop) : {ok : Bool // ok → p} :=
  ⟨false,by simp⟩

private def derive (known : List (Derived l r)) (fuel : Nat) (a b : Term s) :
    {ok : Bool // ok → FromInputs l r a b} := by
  if h : known.any (fun e => ReferenceMatching.equal a e.val.lhs && ReferenceMatching.equal b e.val.rhs) then
    exact ⟨true,fun _ => by
      obtain ⟨e,_,both⟩ := List.any_eq_true.mp h
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
      exact .basis ((ReferenceMatching.equal_iff ..).mp left) ((ReferenceMatching.equal_iff ..).mp right) e.property⟩
  else
    cases fuel with
    | zero => exact failure _
    | succ n =>
      match a, b with
      | .atom x, .atom y =>
        if h : x = y then subst y; exact ⟨true,fun _ => .atom x⟩
        else exact failure _
      | .free f x, .free g y =>
        if h : f = g then
          subst g
          let ds := fun i => derive known n (x i) (y i)
          exact ⟨(List.finRange (s.arity f)).all (fun i => (ds i).val),fun good =>
            .free f x y (fun i => (ds i).property (List.all_eq_true.mp good i (List.mem_finRange _)))⟩
        else exact failure _
      | .comm f a b, .comm g c d =>
        if h : f = g then
          subst g
          let a' := derive known n a c
          let b' := derive known n b d
          exact ⟨a'.val && b'.val,fun h => .comm f (a'.property (Bool.and_eq_true_iff.mp h).1)
            (b'.property (Bool.and_eq_true_iff.mp h).2)⟩
        else exact failure _
      | .ac f a b, .ac g c d =>
        if h : f = g then
          subst g
          let a' := derive known n a c
          let b' := derive known n b d
          exact ⟨a'.val && b'.val,fun h => .ac f (a'.property (Bool.and_eq_true_iff.mp h).1)
            (b'.property (Bool.and_eq_true_iff.mp h).2)⟩
        else exact failure _
      | _, _ => exact failure _

def determined (ks : List I) (p q : RootNarrowing.State s I) (fuel : Nat) :
    {ok : Bool // ok → FromInputs p.input q.input (p.value ()) (q.value ())} :=
  let obs := ks.flatMap (fun i => project fuel (p.input i) (q.input i) (.input i))
  derive obs fuel (p.value ()) (q.value ())

end TamarinAlgebra.CheckedVariants

/-! ## `determined` at every depth

Diagnostics only. `project` and `derive` recurse into the subterms of their
first term, so past the height of the terms they read the depth changes
nothing (`determined_stable`); `determinedRefuted` checks every depth up to
there, and `determined_of_refuted` says `determined` then fails at every
depth. -/
namespace TamarinAlgebra.CheckedVariants
open Rewriting Rewriting.VariantOverlapAgreement
variable {s : Signature} {I : Type} {l r : I → Term s}
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- The height of a term, counting the arguments of a free symbol together. -/
def depthBound : Term s → Nat
  | .var _ | .atom _ => 0
  | .free _ xs => (List.ofFn fun i => depthBound (xs i)).sum + 1
  | .comm _ a b | .ac _ a b => depthBound a + depthBound b + 1

private theorem le_sum (n : Nat) (ns : List Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons m ms ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp
    · have := ih hm; simp only [List.sum_cons]; omega

private theorem flatMap_congr {α β : Type} {xs : List α} {f g : α → List β} (h : ∀ a ∈ xs, f a = g a) :
    xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem depthBound_arg (f : s.FreeSym) (xs : Fin (s.arity f) → Term s) (i : Fin (s.arity f)) :
    depthBound (xs i) < depthBound (.free f xs) := by
  have := le_sum _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩ : depthBound (xs i) ∈ List.ofFn fun i => depthBound (xs i))
  simp only [depthBound]
  omega

omit [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] in
private theorem project_stable (a b : Term s) (known : FromInputs l r a b) (n m : Nat)
    (hn : depthBound a < n) (hm : depthBound a < m) : project n a b known = project m a b known := by
  induction a generalizing b n m with
  | free f x ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    cases b with
    | free g y =>
      simp only [project]
      split
      · rename_i eq
        subst eq
        simp only
        congr 1
        congr 1
        funext i
        have := depthBound_arg f x i
        exact ih i _ _ _ _ (by omega) (by omega)
      · rfl
    | _ => cases n <;> cases m <;> rfl
  | _ => cases n <;> cases m <;> rfl

private theorem derive_stable (known : List (Derived l r)) (a b : Term s) (n m : Nat)
    (hn : depthBound a < n) (hm : depthBound a < m) :
    (derive known n a b).val = (derive known m a b).val := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction a generalizing b n m with
  | var v =>
    rw [derive.eq_def known (n+1), derive.eq_def known (m+1)]
  | atom x =>
    rw [derive.eq_def known (n+1), derive.eq_def known (m+1)]
    split
    · rfl
    · simp only [Nat.casesAuxOn]
      cases b <;> rfl
  | free f x ih =>
    rw [derive.eq_def known (n+1), derive.eq_def known (m+1)]
    split
    · rfl
    · simp only [Nat.casesAuxOn]
      cases b <;> dsimp only
      split
      · rename_i e
        subst e
        dsimp only
        congr 1
        funext i
        have := depthBound_arg f x i
        obtain ⟨n', rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        exact ih i _ n' (by omega) m' (by omega)
      · rfl
  | comm f a c iha ihc =>
    simp only [depthBound] at hn hm
    rw [derive.eq_def known (n+1), derive.eq_def known (m+1)]
    split
    · rfl
    · simp only [Nat.casesAuxOn]
      cases b <;> dsimp only
      split
      · rename_i e
        subst e
        dsimp only
        obtain ⟨n', rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [iha _ n' (by omega) m' (by omega), ihc _ n' (by omega) m' (by omega)]
      · rfl
  | ac f a c iha ihc =>
    simp only [depthBound] at hn hm
    rw [derive.eq_def known (n+1), derive.eq_def known (m+1)]
    split
    · rfl
    · simp only [Nat.casesAuxOn]
      cases b <;> dsimp only
      split
      · rename_i e
        subst e
        dsimp only
        obtain ⟨n', rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [iha _ n' (by omega) m' (by omega), ihc _ n' (by omega) m' (by omega)]
      · rfl

/-- A depth past which `determined` does not change. -/
def determinedBound (ks : List I) (p : RootNarrowing.State s I) : Nat :=
  (ks.map fun i => depthBound (p.input i)).sum + depthBound (p.value ())

theorem determined_stable (ks : List I) (p q : RootNarrowing.State s I) (n m : Nat)
    (hn : determinedBound ks p < n) (hm : determinedBound ks p < m) :
    (determined ks p q n).val = (determined ks p q m).val := by
  unfold determined
  dsimp only
  have same : ks.flatMap (fun i => project n (p.input i) (q.input i) (.input i)) =
      ks.flatMap (fun i => project m (p.input i) (q.input i) (.input i)) := by
    apply flatMap_congr
    intro i mem
    have := le_sum _ _ (List.mem_map_of_mem (f := fun i => depthBound (p.input i)) mem)
    unfold determinedBound at hn hm
    exact project_stable _ _ _ _ _ (by omega) (by omega)
  rw [same]
  unfold determinedBound at hn hm
  exact derive_stable _ _ _ _ _ (by omega) (by omega)

/-- `determined` fails at every depth up to `determinedBound`, and so at every depth. -/
def determinedRefuted (ks : List I) (p q : RootNarrowing.State s I) : Bool :=
  (List.range (determinedBound ks p + 2)).all fun n => !(determined ks p q n).val

theorem determined_of_refuted {ks : List I} {p q : RootNarrowing.State s I} (h : determinedRefuted ks p q)
    (fuel : Nat) : (determined ks p q fuel).val = false := by
  unfold determinedRefuted at h
  have below (n : Nat) (lt : n < determinedBound ks p + 2) : (determined ks p q n).val = false := by
    simpa using List.all_eq_true.mp h n (List.mem_range.mpr lt)
  by_cases small : fuel < determinedBound ks p + 2
  · exact below fuel small
  · rw [determined_stable ks p q fuel (determinedBound ks p + 1) (by omega) (by omega)]
    exact below _ (by omega)

end TamarinAlgebra.CheckedVariants
