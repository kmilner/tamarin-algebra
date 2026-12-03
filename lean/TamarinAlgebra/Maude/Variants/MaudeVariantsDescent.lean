import TamarinAlgebra.Maude.Variants.MaudeVariantsSearchProofs
import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowRedex

/-!
# What one narrowing step is to establish

What one narrowing step establishes, as a proposition (`NarrowSpec`), so
that the proof of the contract of the Maude variants export
(`TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsGen`, `TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsProof`) can
assume it; `TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsContract` proves it from
`MaudeVariants.narrow_spec'`. `CoherentTh` and `SortedProducts` are those of
`TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowRedex`; `NarrowGood` and `NarrowDescent` are
restated next to `TheoryMaudeVariants.narrow_spec` as `GoodVariant` and
`Descent`.
-/
namespace TamarinAlgebra.MaudeVariants
open TamarinAlgebra MaudeUnify Rewriting

variable {y : Syms}

/-- A variant fit for narrowing (`TheoryMaudeVariants.GoodVariant`). -/
def NarrowGood (v : Variant y) : Prop :=
  v.term.Wf ∧ (∀ d ∈ v.subst, d.Wf) ∧ ∀ j ∈ v.term.vars, ∃ d ∈ v.subst, j ∈ d.vars

/-- The children of a variant descend from it (`TheoryMaudeVariants.Descent`,
with `SortedProducts`). -/
def NarrowDescent (th : Theory y) (v : Variant y) (kids : Array (Variant y)) : Prop :=
  ∀ δ : Nat → Term (Sig y), (∀ j, HasSort (δ j) (v.sortFn j)) →
    (∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d)) →
    SortedProducts (LhsHead th) (Dag.eval δ v.term) →
    ¬ Normal (ruleRoot th.rules) (Dag.eval δ v.term) →
    ∃ k ∈ kids.toList, ∃ u, StepModulo (ruleRoot th.rules) (Dag.eval δ v.term) u ∧
      ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (k.sortFn j)) ∧ k.subst.size = v.subst.size ∧
        (∀ j (hv : j < v.subst.size) (hk : j < k.subst.size),
          EquivB (Dag.eval δ v.subst[j]) (Dag.eval η k.subst[j])) ∧
        Reduces (ruleRoot th.rules) u (Dag.eval η k.term)

/-- The statement of `TheoryMaudeVariants.narrow_spec`. -/
def NarrowSpec [Interrupt] : Prop :=
  ∀ {y : Syms} {th : Theory y}, th.Good → CoherentTh th →
    (∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k)) →
    (∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e') →
    (∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) → ∀ fuel : Nat,
    ∃ Ok : UCache y → Prop, Ok {} ∧ (∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') ∧
      ∀ c v kids c', Ok c → NarrowGood v → narrow th fuel c v = some (kids, c') →
        NarrowDescent th v kids ∧ ∀ k ∈ kids.toList, NarrowGood k

end TamarinAlgebra.MaudeVariants
