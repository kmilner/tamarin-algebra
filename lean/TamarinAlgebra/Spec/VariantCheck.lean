import TamarinAlgebra.Spec.Variants

/-!
# Closed families of variants

The families the variant checker accepts, stated without reference to how it
computes. A family of substitutions is `Closed` for a query when every member
is normal on the observed variables (`NormalMember`), some member subsumes the
normalized query (`Starts`), and every normalized one-step narrowing successor
of a member is subsumed by a member (`Folds`, with `Successor`, `OneStep`,
`Completed` and `Subsumed`). On a canonical presentation a closed family is a
complete family of variants.

The checker may report an exhausted budget only for a reason stated here: a
term it has to normalize (`Demand`: a query term, its instance by a member, or
a value of a most general successor of a member, `MostGeneral`) has a long
rewrite path, or the work limit is below `Charge`, the number of positions
that are not variables in the normalized layers (`Overcharged`, counted with
`sites` and `idle` of `Spec/Variants.lean`).
-/

namespace TamarinAlgebra.VariantCertificate
open Rewriting
variable {s : Signature}

/-- The values are normal forms of the instantiated query. -/
def Completed (R : Root s) (q : List (Term s)) (σ : Substitution s) (values : List (Term s)) : Prop :=
  Aligned (fun t u => NormalForm R (σ.apply t) u) q values

/-- One substitution turns the images of the first substitution on the
observed variables, and its values, into those of the second one. -/
def Subsumed (q : List (Term s)) (σ : Substitution s) (values : List (Term s))
    (τ : Substitution s) (others : List (Term s)) : Prop :=
  ∃ θ : Substitution s, (∀ v, Observed q v → EquivB (τ.image v) (θ.apply (σ.image v))) ∧
    Aligned (fun u w => EquivB u (θ.apply w)) others values

/-- Exactly one entry takes a rewrite step. -/
inductive OneStep (R : Root s) : List (Term s) → List (Term s) → Prop
  | here {t u : Term s} (ts : List (Term s)) : StepModulo R t u → OneStep R (t :: ts) (u :: ts)
  | later (t : Term s) {ts us : List (Term s)} : OneStep R ts us → OneStep R (t :: ts) (t :: us)

/-- The substitution is normal on the observed variables. -/
def NormalMember (R : Root s) (q : List (Term s)) (σ : Substitution s) : Prop :=
  ∀ v, Observed q v → Normal R (σ.image v)

/-- Some member subsumes the normalized query. -/
def Starts (R : Root s) (q : List (Term s)) (family : List (Substitution s)) : Prop :=
  ∃ σ ∈ family, ∃ values first, Completed R q σ values ∧ Completed R q .identity first ∧
    Subsumed q σ values .identity first

/-- Every normalized one-step narrowing successor of the member is subsumed
by a member. A narrowing successor instantiates the member, keeping its
images normal, and rewrites one of the instantiated values once. -/
def Folds (R : Root s) (q : List (Term s)) (family : List (Substitution s)) (σ : Substitution s) : Prop :=
  ∀ values, Completed R q σ values → ∀ τ : Substitution s,
    (∀ v, Observed q v → Normal R (τ.apply (σ.image v))) →
    ∀ raw, OneStep R (values.map τ.apply) raw → ∀ next, Aligned (NormalForm R) raw next →
    ∃ σ' ∈ family, ∃ values', Completed R q σ' values' ∧ Subsumed q σ' values' (τ.compose σ) next

/-- The families the checker has to accept. -/
structure Closed (R : Root s) (q : List (Term s)) (family : List (Substitution s)) : Prop where
  normal : ∀ σ ∈ family, NormalMember R q σ
  start : Starts R q family
  step : ∀ σ ∈ family, Folds R q family σ

/-- A narrowing successor of a member: an instance of the member that keeps
its images normal, with one rewrite step in one of the instantiated values. -/
def Successor (R : Root s) (q : List (Term s)) (σ : Substitution s) (values : List (Term s))
    (τ : Substitution s) (raw : List (Term s)) : Prop :=
  (∀ v, Observed q v → Normal R (τ.apply (σ.image v))) ∧ OneStep R (values.map τ.apply) raw

/-- No successor of the member is properly more general: a successor of
which this one is an instance is an instance of this one. -/
def MostGeneral (R : Root s) (q : List (Term s)) (σ : Substitution s) (values : List (Term s))
    (τ : Substitution s) (raw : List (Term s)) : Prop :=
  ∀ τ' raw', Successor R q σ values τ' raw' →
    Subsumed q (τ'.compose σ) raw' (τ.compose σ) raw →
    Subsumed q (τ.compose σ) raw (τ'.compose σ) raw'

/-- The terms a check has to normalize: the query, the instantiated queries,
and the values of the most general narrowing successors of the members. -/
inductive Demand (R : Root s) (q : List (Term s)) (family : List (Substitution s)) : Term s → Prop
  | query {t : Term s} : t ∈ q → Demand R q family t
  | member {σ : Substitution s} {t : Term s} : σ ∈ family → t ∈ q → Demand R q family (σ.apply t)
  | successor {σ τ : Substitution s} {values raw : List (Term s)} {t : Term s} : σ ∈ family →
      Completed R q σ values → Successor R q σ values τ raw → MostGeneral R q σ values τ raw →
      t ∈ raw → Demand R q family t

/-- The positions at which the narrowing layer of a member with these values
looks for steps: the positions of the values that are not variables, in the
slots whose query term is not a variable. -/
def Charge (q values : List (Term s)) : Nat :=
  ((q.zip values).map fun e => if idle e.1 then 0 else sites e.2).sum

/-- The work limit is below the positions of the narrowing layers of the
members, added up. -/
def Overcharged (R : Root s) (q : List (Term s)) (family : List (Substitution s)) (work : Nat) : Prop :=
  ∃ rows : List (List (Term s)), Aligned (Completed R q) family rows ∧ work < (rows.map (Charge q)).sum

end TamarinAlgebra.VariantCertificate
