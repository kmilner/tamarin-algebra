import Tamarin.MaudeVariantsSearchProofs

/-!
# What one narrowing step is to establish

The statement of `TheoryMaudeVariants.narrow_spec`
(`Tamarin.TheoryMaudeVariantsContract`) as a proposition (`NarrowSpec`), so
that the proof of the contract of the Maude variants export can assume it
before it is proved. The definitions are copies of those next to
`narrow_spec`, which the contract module converts.
-/
namespace Tamarin.MaudeVariants
open Tamarin MaudeUnify Rewriting

variable {y : Syms}

/-- Every AC product of the term has the sort of its operator
(`TheoryMaudeVariants.ProductsSorted`). -/
def SortedProducts {s : Signature} : Term s → Prop
  | .var _ => True
  | .atom _ => True
  | .free _ args => ∀ i, SortedProducts (args i)
  | .comm _ a b => SortedProducts a ∧ SortedProducts b
  | .ac f a b => HasSort (.ac f a b) (s.acSort f) ∧ SortedProducts a ∧ SortedProducts b

/-- A variant fit for narrowing (`TheoryMaudeVariants.GoodVariant`). -/
def NarrowGood (v : Variant y) : Prop :=
  v.term.Wf ∧ (∀ d ∈ v.subst, d.Wf) ∧ ∀ j ∈ v.term.vars, ∃ d ∈ v.subst, j ∈ d.vars

/-- `TheoryMaudeVariants.Coherent`. -/
def NarrowCoherent (th : Theory y) : Prop :=
  ∀ e ∈ th.eqs, ∀ f ps, e.lhs = .ac f ps → ∃ e' ∈ th.eqs,
    (Tuple.make #[e'.lhs] e'.sorts).Inst (Tuple.make #[.ac f (ps ++ [.var e.sorts.size])]
      (e.sorts.push (y.ac.getD f .msg).toSort))

/-- `TheoryMaudeVariants.Descent`. -/
def NarrowDescent (th : Theory y) (v : Variant y) (kids : Array (Variant y)) : Prop :=
  ∀ δ : Nat → Term (Sig y), (∀ j, HasSort (δ j) (v.sortFn j)) →
    (∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d)) →
    SortedProducts (Dag.eval δ v.term) →
    ¬ Normal (ruleRoot th.rules) (Dag.eval δ v.term) →
    ∃ k ∈ kids.toList, ∃ u, StepModulo (ruleRoot th.rules) (Dag.eval δ v.term) u ∧
      ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (k.sortFn j)) ∧ k.subst.size = v.subst.size ∧
        (∀ j (hv : j < v.subst.size) (hk : j < k.subst.size),
          EquivB (Dag.eval δ v.subst[j]) (Dag.eval η k.subst[j])) ∧
        Reduces (ruleRoot th.rules) u (Dag.eval η k.term)

/-- The statement of `TheoryMaudeVariants.narrow_spec`. -/
def NarrowSpec [Interrupt] : Prop :=
  ∀ {y : Syms} {th : Theory y}, th.Good → NarrowCoherent th →
    (∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k)) →
    (∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e') →
    (∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) → ∀ fuel : Nat,
    ∃ Ok : UCache y → Prop, Ok {} ∧ (∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') ∧
      ∀ c v kids c', Ok c → NarrowGood v → narrow th fuel c v = some (kids, c') →
        NarrowDescent th v kids ∧ ∀ k ∈ kids.toList, NarrowGood k

end Tamarin.MaudeVariants
