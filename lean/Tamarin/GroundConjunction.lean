import Tamarin.VariableElimination

/-!
# Assembling ground answers for conjunctions

Each component must have a complete singleton answer whose images on all
observed variables are ground. A merged substitution must agree with every
component on its observed variables. This permits shared variables only when
their bindings agree modulo B; it does not assume independent equations.
Rust currently constructs this merge and checks identical canonical ground
terms. The representation and merge checks remain integration obligations.
-/
namespace Tamarin

def Term.Ground {sig : Signature} (t : Term sig) : Prop :=
  ∀ v, ¬ t.Occurs v

theorem Term.Ground.apply_eq {sig : Signature} {t : Term sig}
    (h : t.Ground) (σ : Substitution sig) : σ.apply t = t := by
  calc
    σ.apply t = t.subst Term.var :=
      t.subst_eq_of_agree σ.image Term.var (fun v hv => False.elim (h v hv))
    _ = t := t.subst_id

end Tamarin
