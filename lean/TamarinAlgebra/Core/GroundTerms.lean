import TamarinAlgebra.Core.VariableElimination

/-!
# Ground terms

A term is ground when no variable occurs in it. Every substitution fixes a
ground term.
-/
namespace TamarinAlgebra

def Term.Ground {sig : Signature} (t : Term sig) : Prop :=
  ∀ v, ¬ t.Occurs v

theorem Term.Ground.apply_eq {sig : Signature} {t : Term sig}
    (h : t.Ground) (σ : Substitution sig) : σ.apply t = t := by
  calc
    σ.apply t = t.subst Term.var :=
      t.subst_eq_of_agree σ.image Term.var (fun v hv => False.elim (h v hv))
    _ = t := t.subst_id

end TamarinAlgebra
