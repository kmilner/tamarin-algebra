import TamarinAlgebra

namespace TamarinAlgebra.ExistingSpecAudit
open Pairing (signature PTerm PSubst)
open Rewriting

private abbrev msg (id : Nat) : Variable := ⟨id, .msg⟩
private abbrev x := msg 0
private abbrev y := msg 1
private abbrev u := msg 2
private abbrev v := msg 3
private abbrev w := msg 4
private def offset (n : Variable) : PTerm := .comm 7 (.var n) (.atom (8, .pub))
private def query : Problem signature :=
  [⟨.ac 0 (.var x) (offset u), .ac 0 (.var y) (offset v)⟩]

-- All four variables can consistently name the same still-open message.
private def collapse : PSubst where
  image n := if n ∈ [x,y,u,v] then .var w else .var n
  support := [x,y,u,v]
  outside := by intro n hn; simp [hn]
  sorted := by
    intro n
    split
    · next h =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> exact .var w
    · exact .var n

-- Syntactically different, same-head offsets may coalesce under a later
-- substitution. Neither the swapped nor the positive shared-residual branch
-- can cover this solution, so distinctness of two offsets has to be stated
-- for every substitution, not for the terms as written.
example : offset u ≠ offset v ∧ query.Solves collapse ∧
    ¬ (EquivB (collapse.image x) (collapse.apply (offset v)) ∨
       ∃ r, EquivB (collapse.image x) (.ac 0 r (collapse.apply (offset v)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have bad := Term.comm.inj e
    have : u = v := Term.var.inj bad.2.1
    contradiction
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact .refl _
  · rintro (h | ⟨r,h⟩) <;> cases h.head_eq

example {sig : Signature} (f : sig.ACSym) (a b : sig.Atom) :
    EquivB (FlatAC.term f [a,b]) (FlatAC.term f [b,a]) := .ac_swap _ _ _


-- The generic rule relation accepts rules with extra RHS variables. A
-- variant's mathematical output can then introduce a variable independently
-- of every input and substitution range. Exercise the value-side scope
-- obligation before generalizing the current range-restricted rule schemas.
private def start : PTerm := .free (.other 90 0) Fin.elim0
private def extraRules : List (Equation signature) := [⟨start, .var w⟩]
private def valueOnly : Variant signature := ⟨Substitution.identity, [.var w]⟩

private theorem varsNormal : Normalized (ruleRoot extraRules) Substitution.identity := by
  apply (ConstructorVariants.constructor_normal extraRules ?_).1
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  trivial

private theorem noObserved (n : Variable) : ¬ Observed [start] n := by
  rintro ⟨_,hm,ht⟩
  obtain rfl := List.mem_singleton.mp hm
  obtain ⟨i,_⟩ := ht
  exact Fin.elim0 i

private theorem startSorted : HasSort start .msg := .free _ _ fun i => Fin.elim0 i

example : CompleteVariants (ruleRoot extraRules) [start] [valueOnly] ∧
    valueOnly.Safe [start] [] ∧
    (∀ n, ¬ Observed [start] n → valueOnly.subst.image n = .var n) ∧
    (∀ n, Observed [start] n → ∀ a, (valueOnly.subst.image n).Occurs a → Observed [start] a ∨ a ∉ [w]) ∧
    ¬ valueOnly.Safe [start] [w] := by
  have domain : ∀ n, ¬ Observed [start] n → valueOnly.subst.image n = .var n := fun _ _ => rfl
  have ranges (avoid : List Variable) : ∀ n, Observed [start] n → ∀ a,
      (valueOnly.subst.image n).Occurs a → Observed [start] a ∨ a ∉ avoid :=
    fun n hn => False.elim (noObserved n hn)
  refine ⟨⟨?_, ?_⟩, ⟨domain, ranges [], fun _ _ _ _ => Or.inr List.not_mem_nil⟩,
    domain, ranges [w], fun unsafeValue => ?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨varsNormal, ⟨⟨?_, varsNormal w, ?_⟩, trivial⟩⟩
    · rw [show valueOnly.subst.apply start = start from Substitution.apply_identity start]
      exact .step ⟨_, _, .refl _, .root ⟨_, List.mem_singleton_self _, Substitution.identity,
        (Substitution.apply_identity _).symm, rfl⟩, .refl _⟩
    · intro s hs
      exact .widen (.var w) (Term.rootSort_le hs)
  · intro ρ _ values hv
    cases values with
    | nil => contradiction
    | cons t ts =>
      cases ts with
      | cons => exact False.elim hv.2
      | nil =>
        have hn : Normal (ruleRoot extraRules) t := hv.1.2.1
        have hsort : HasSort t w.sort := hv.1.2.2 _ (startSorted.subst ρ.image ρ.sorted)
        let δ := Substitution.binding w t hsort
        have hnorm : Normalized (ruleRoot extraRules) δ := by
          intro n
          by_cases he : n = w
          · subst n
            simpa [δ] using hn
          · rw [show δ.image n = .var n from Substitution.binding_image_other _ _ _ _ he]
            exact varsNormal n
        refine ⟨valueOnly, List.mem_singleton_self _, δ, hnorm, fun n hn => False.elim (noObserved n hn), ?_⟩
        change EquivB t (δ.image w) ∧ True
        simp only [δ, Substitution.binding_image_self]
        exact ⟨.refl _, trivial⟩
  · have captured := unsafeValue.values (.var w) (List.mem_singleton_self _) w rfl
    exact captured.elim (noObserved w) (fun h => h (List.mem_singleton_self _))

end TamarinAlgebra.ExistingSpecAudit
