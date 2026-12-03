import TamarinAlgebra.Maude.Variants.MaudeVariantsClosure

/-!
# Families closed by descent, carried between signatures

`Reach` is `MaudeVariantsClosure.Closed` without the normality of the
members' images: what the search of the Maude variants generator establishes
in its own signature. A `Bridge` maps the terms of a signature `t` into a
signature `g` and back, carrying rewrite steps; `Corr` relates a member over
`t` to a member over `g`. `MaudeVariantsTransport.closed` carries `Reach` over
`g` to `Closed` over `t`.
-/
namespace TamarinAlgebra.MaudeVariantsReach
open Rewriting VariantJoin MaudeOperations ReferenceVariantFrontier TupleNarrowingFrontier MaudeVariantsClosure

/-- `Closed` without the normality of the members' images on the keys. -/
structure Reach {s : Signature} {n : Nat} (rules : List (Equation s)) (query : Fin n → Term s)
    (members : List (Point s n)) : Prop where
  reached : ∀ p ∈ members, ∀ i, Reduces (ruleRoot rules) (p.assignment.apply (query i)) (p.value i)
  start : ∃ m ∈ members, ∃ θ : Substitution s,
    ∀ k : Key (keysOf query), EquivB (.var k.val) (θ.apply (m.assignment.image k.val))
  descends : ∀ p ∈ members, ∀ δ : Substitution s,
    (∀ k : Key (keysOf query), Normal (ruleRoot rules) (δ.apply (p.assignment.image k.val))) →
    (¬ ∀ i, Normal (ruleRoot rules) (δ.apply (p.value i))) → Descends rules query members p δ

/-- Maps between the terms of `t` and of `g`: `back` undoes `emb`, both keep
variables, sorts, B-equivalence and instantiation; a step of `rt` is a step of
`rg` on the images, a step of `rg` from an image comes back as a step of `rt`,
and `back` carries reductions of `rg` to reductions of `rt`. -/
structure Bridge {t g : Signature} (rt : Root t) (rg : Root g) where
  emb : Term t → Term g
  back : Term g → Term t
  back_emb : ∀ a, back (emb a) = a
  emb_var : ∀ v, emb (.var v) = .var v
  back_var : ∀ v, back (.var v) = .var v
  emb_occurs : ∀ a v, (emb a).Occurs v ↔ a.Occurs v
  emb_subst : ∀ (σ : Variable → Term t) a, emb (a.subst σ) = (emb a).subst fun v => emb (σ v)
  back_subst : ∀ (σ : Variable → Term g) a, back (a.subst σ) = (back a).subst fun v => back (σ v)
  emb_sort : ∀ {a k}, HasSort a k → HasSort (emb a) k
  back_sort : ∀ {a k}, HasSort a k → HasSort (back a) k
  emb_equiv : ∀ {a b}, EquivB a b → EquivB (emb a) (emb b)
  back_equiv : ∀ {a b}, EquivB a b → EquivB (back a) (back b)
  emb_step : ∀ {a b}, StepModulo rt a b → StepModulo rg (emb a) (emb b)
  emb_step_back : ∀ {a u}, StepModulo rg (emb a) u → StepModulo rt a (back u)
  back_reduces : ∀ {a b}, Reduces rg a b → Reduces rt (back a) (back b)

/-- The member `p'` over `g` stands for the member `p` over `t`: their images on
the keys of the query and their values agree through `emb`. -/
def Corr {t g : Signature} {rt : Root t} {rg : Root g} (B : Bridge rt rg) {n : Nat} (query : Fin n → Term t)
    (p : Point t n) (p' : Point g n) : Prop :=
  (∀ k : Key (keysOf query), EquivB (B.emb (p.assignment.image k.val)) (p'.assignment.image k.val)) ∧
    ∀ i, EquivB (B.emb (p.value i)) (p'.value i)

end TamarinAlgebra.MaudeVariantsReach
