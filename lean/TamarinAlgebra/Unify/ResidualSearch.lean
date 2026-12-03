import TamarinAlgebra.Core.Commutative
import TamarinAlgebra.Core.FiniteOccurs
import TamarinAlgebra.Match.MatchingFree

/-! An ordinary residual substitution is shared by the entire worklist.
The denotation also observes bindings for variables erased from the remainder,
including variables in other operand images. -/
namespace TamarinAlgebra.Residual
variable {sig : Signature} (observed : Variable → Prop)

/-- A continuation δ must solve every remaining equation and instantiate
the accumulated images of all observed variables with the same substitution.
Fresh internal variables can remain outside the observation set. -/
def Denotes (p : Problem sig) (θ ρ : Substitution sig) : Prop :=
  ∃ δ, p.Solves δ ∧ ∀ v, observed v → EquivB (ρ.image v) (δ.apply (θ.image v))

theorem start (p : Problem sig) (live : ∀ v, p.Occurs v → observed v) (ρ : Substitution sig) :
    Denotes observed p .identity ρ ↔ p.Solves ρ := by
  constructor
  · rintro ⟨δ, hd, agree⟩
    intro e he
    exact (e.lhs.subst_equiv _ _ (fun v hv => agree v (live v ⟨e, he, .inl hv⟩))).trans
      ((hd _ he).trans (e.rhs.subst_equiv _ _ (fun v hv => agree v (live v ⟨e, he, .inr hv⟩))).symm)
  · intro h
    exact ⟨ρ, h, fun _ _ => .refl _⟩

theorem equivalent {p q : Problem sig} (h : ∀ δ, p.Solves δ ↔ q.Solves δ)
    (θ ρ : Substitution sig) : Denotes observed p θ ρ ↔ Denotes observed q θ ρ := by
  simp only [Denotes, h]

/-- Reordering pending equations includes suspending an open AC equation
until a sibling produces a binding or proves a clash. -/
theorem perm {p q : Problem sig} (h : p.Perm q) (θ ρ : Substitution sig) :
    Denotes observed p θ ρ ↔ Denotes observed q θ ρ :=
  equivalent observed (fun _ => by simp only [Problem.Solves, h.mem_iff]) θ ρ

theorem discard {a b : Term sig} (h : EquivB a b) (p : Problem sig) (θ ρ : Substitution sig) :
    Denotes observed (⟨a,b⟩ :: p) θ ρ ↔ Denotes observed p θ ρ :=
  equivalent observed (fun δ => by simp [Problem.Solves, Substitution.apply, h.subst δ.image]) θ ρ

theorem positional (f : sig.FreeSym) (xs ys : Fin (sig.arity f) → Term sig)
    (p : Problem sig) (θ ρ : Substitution sig) :
    Denotes observed (⟨.free f xs, .free f ys⟩ :: p) θ ρ ↔
      Denotes observed (Matching.children f xs ys ++ p) θ ρ :=
  equivalent observed (fun δ => by
    simp [Problem.Solves, Matching.children, Substitution.apply, Term.subst,
      Matching.free_equiv_iff, or_imp, forall_and]) θ ρ

theorem bind (v : Variable) (t : Term sig) (ht : HasSort t v.sort) (ho : ¬ t.Occurs v)
    (p : Problem sig) (θ ρ : Substitution sig) :
    let β := Substitution.binding v t ht
    Denotes observed (⟨.var v,t⟩ :: p) θ ρ ↔ Denotes observed (p.substitute β) (β.compose θ) ρ := by
  let β := Substitution.binding v t ht
  constructor
  · rintro ⟨δ, hd, agree⟩
    refine ⟨δ, VariableElimination.eliminate_complete v t ht p δ hd, fun w hw => ?_⟩
    have factor := Substitution.binding_factor v t ht δ (hd _ (List.mem_cons_self ..))
    have lifted := (θ.image w).subst_equiv δ.image (δ.compose β).image (fun u _ => factor u)
    exact (agree w hw).trans ((Substitution.apply_compose δ β (θ.image w)) ▸ lifted)
  · rintro ⟨δ, hd, agree⟩
    refine ⟨δ.compose β, VariableElimination.eliminate_sound v t ht ho p δ hd, fun w hw => ?_⟩
    rw [Substitution.apply_compose]
    exact agree w hw

theorem swap (a b : Term sig) (p : Problem sig) (θ ρ : Substitution sig) :
    Denotes observed (⟨a,b⟩ :: p) θ ρ ↔ Denotes observed (⟨b,a⟩ :: p) θ ρ :=
  equivalent observed (fun δ => by
    simp only [Problem.Solves, List.forall_mem_cons]
    exact and_congr ⟨EquivB.symm, EquivB.symm⟩ Iff.rfl) θ ρ

end TamarinAlgebra.Residual
