import TamarinAlgebra.Variants.Join.VariantJoin
import TamarinAlgebra.Core.SortClash

/-! Lift ordinary unification of rows to complete, reconstructible variants
of a packed query. Observation indices can repeat and can occur in any
caller-selected order. -/
namespace TamarinAlgebra.Rewriting.VariantJoin
variable {sig : Signature} {I A B : Type}

/-- Indexed form of the variant contract used during a join. A normalized
caller assignment and normal proposed outputs describe a real answer exactly
when they are simultaneous instances of a row. -/
def Exact (R : Root sig) (ids : I → Variable) (query : A → Term sig)
    (rows : List (Row sig I A)) : Prop :=
  ∀ ρ : Substitution sig, Normalized R ρ → ∀ y, (∀ a, Normal R (y a)) →
    ((∀ a, NormalForm R (ρ.apply (query a)) (y a)) ↔
      ∃ q ∈ rows, Denotes R q (fun i => ρ.image (ids i)) y)

private theorem transport_sort {a b : Term sig} (eq : EquivB a b) {k} (h : HasSort a k) : HasSort b k :=
  Term.checkSort_sound _ _ (SortClash.check_equiv eq k ▸ Term.checkSort_complete h)

/-- Specializing a genuine local variant reduction gives an actual normal
form whenever its instantiated output is still normal. A variable observation
may narrow in sort and its normal image is preserved modulo B. -/
theorem form_of_instance {rules : List (Equation sig)} {t u out : Term sig}
    {ρ σ δ : Substitution sig} (hρ : Normalized (ruleRoot rules) ρ) (typed : HasSort t t.rootSort)
    (agree : ∀ v, t.Occurs v → EquivB (ρ.image v) ((δ.compose σ).image v))
    (nf : NormalForm (ruleRoot rules) (σ.apply t) u)
    (value : EquivB out (δ.apply u)) (norm : Normal (ruleRoot rules) out) :
    NormalForm (ruleRoot rules) (ρ.apply t) out := by
  have eq := t.subst_equiv _ _ agree
  change EquivB (ρ.apply t) ((δ.compose σ).apply t) at eq
  rw [Substitution.apply_compose] at eq
  have red := (Reduces.basis eq).trans ((SpecializedFresh.reduces_subst rules δ nf.1).trans (.basis value.symm))
  refine ⟨red,norm,?_⟩
  have sorted : HasSort out t.rootSort :=
    transport_sort value.symm ((nf.2.2 _ (typed.subst σ.image σ.sorted)).subst δ.image δ.sorted)
  cases t with
  | var v => exact fun _ h => transport_sort (normal_reduces_equiv red (hρ v)) h
  | atom | free | comm | ac => intro k h; have hk := Term.rootSort_le h; exact .widen sorted hk

end TamarinAlgebra.Rewriting.VariantJoin
