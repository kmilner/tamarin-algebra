import TamarinAlgebra.Variants.Narrowing.NarrowingPositions
import TamarinAlgebra.Variants.Check.VariantFrontier

/-! Complete one-step narrowing assembled from ordinary unifiers. Each branch
keeps a substitution on all visible variables and a replacement term. When
the replacement is put back under a parent, the same substitution is applied
to every untouched sibling. -/
namespace TamarinAlgebra.Rewriting.RootNarrowing
open VariantJoin ACSubproductReduction
variable {s : Signature} {I : Type}

structure Branch (s : Signature) where
  subst : Substitution s
  value : Term s

/-- Any specialized semantic transition has a branch covering the visible
variables and the result with a single witness. The admissibility predicate
can, for example, require every instantiated input image to be normal. -/
def CoversStep (scope : Variable → Prop) (admit : Substitution s → Prop)
    (step : Substitution s → Term s → Prop) (branches : Branch s → Prop) : Prop :=
  ∀ ρ, admit ρ → ∀ u, step ρ u → ∃ b, branches b ∧ FitsOn scope ρ u b.subst b.value

/-- Standardizing a rule apart preserves both sides under a single
assignment. For an AC extension the remainder variable is renamed as well. -/
def Schema.Presents {R : Root s} (p : Schema R) (r : Equation s) : Prop :=
  ∃ π : VariablePermutation, p.lhs = (π.subst s).apply r.lhs ∧ p.rhs = (π.subst s).apply r.rhs

theorem Schema.Presents.instance {R : Root s} {p : Schema R} {r : Equation s}
    (hp : p.Presents r) (τ : Substitution s) :
    ∃ η : Substitution s, η.apply p.lhs = τ.apply r.lhs ∧ η.apply p.rhs = τ.apply r.rhs := by
  obtain ⟨π,l,h⟩ := hp
  exact ⟨τ.compose (π.inverse.subst s),by rw [l,Substitution.apply_compose,π.inverse_apply],
    by rw [h,Substitution.apply_compose,π.inverse_apply]⟩

inductive Frame (s : Signature) where
  | free (f : s.FreeSym) (xs : Fin (s.arity f) → Term s) (i : Fin (s.arity f))
  | comm (f : s.CSym) (sibling : Term s)
  | ac (f : s.ACSym) (rest : Option (Term s))

def Frame.fill : Frame s → Substitution s → Term s → Term s
  | .free f xs i, ρ, v => .free f (fun j => if j = i then v else ρ.apply (xs j))
  | .comm f t, ρ, v => .comm f v (ρ.apply t)
  | .ac f rest, ρ, v => plug f (rest.map ρ.apply) v

def Frame.Uses (frame : Frame s) (w : Variable) : Prop :=
  match frame with
  | .free _ xs i => ∃ j, j ≠ i ∧ (xs j).Occurs w
  | .comm _ t => t.Occurs w
  | .ac _ rest => ∃ t ∈ rest, t.Occurs w

/-- A proper AC complement may contain repeated variables and may grow a
different number of factors under the specialization. -/
theorem Frame.fits {scope : Variable → Prop} {ρ : Substitution s} {u : Term s} {b : Branch s}
    (frame : Frame s) (tracked : ∀ w, frame.Uses w → scope w)
    (fit : FitsOn scope ρ u b.subst b.value) :
    FitsOn scope ρ (frame.fill ρ u) b.subst (frame.fill b.subst b.value) := by
  obtain ⟨η,agree,value⟩ := fit
  refine ⟨η,agree,?_⟩
  have sibling (t : Term s) (mem : ∀ w, t.Occurs w → frame.Uses w) :
      EquivB (ρ.apply t) (η.apply (b.subst.apply t)) := by
    rw [← Substitution.apply_compose]
    exact t.subst_equiv _ _ (fun w h => agree w (tracked w (mem w h)))
  cases frame with
  | free f xs i =>
    apply EquivB.free
    intro j
    by_cases e : j = i
    · simpa [Frame.fill,e,Substitution.apply] using value
    · simpa [Frame.fill,e,Substitution.apply] using sibling (xs j) (fun _ hv => ⟨j,e,hv⟩)
  | comm f t => exact .comm_congr f value (sibling t (fun _ h => h))
  | ac f rest =>
    cases rest with
    | none => exact value
    | some t => exact .ac_congr f value (sibling t (fun _ h => ⟨t,rfl,h⟩))

/-- Completeness at a source position, including all rewrites that become
possible only after specializing that position. -/
abbrev Search (R : Root s) (scope : Variable → Prop) (admit : Substitution s → Prop)
    (t : Term s) := CoversStep scope admit (fun ρ u => StepModulo R (ρ.apply t) u)

variable {R : Root s} {scope : Variable → Prop} {admit : Substitution s → Prop}
    {roots : Branch s → Prop}

end TamarinAlgebra.Rewriting.RootNarrowing
