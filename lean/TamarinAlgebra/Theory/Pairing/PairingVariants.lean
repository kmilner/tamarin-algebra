import TamarinAlgebra.Theory.Pairing.Pairing

/-! Finite variants for the first pairing fragment. Completeness ranges over
finite sorted NORMALIZED substitutions, including nonground ones. Both input
images and all query components must factor through ONE shared substitution;
the instantiated variant value is not normalized again. -/
namespace TamarinAlgebra.Pairing

def Normalized (σ : PSubst) : Prop := ∀ v, Normal (σ.image v)
def Observed (q : List PTerm) (v : Variable) : Prop := ∃ t ∈ q, t.Occurs v

def Covers (q : List PTerm) (ρ σ : PSubst) : Prop :=
  ∃ δ : PSubst, Normalized δ ∧
    (∀ v, Observed q v → ρ.image v = δ.apply (σ.image v)) ∧
    ∀ t ∈ q, normalize (ρ.apply t) = δ.apply (normalize (σ.apply t))

/-- Sound variant values are the unique normal forms of instantiated queries.
The substitution itself is finite and sorted by its type. Restricting domains,
freshness, and idempotence are additional obligations at the output boundary. -/
def CompleteVariants (q : List PTerm) (answers : List PSubst) : Prop :=
  (∀ σ ∈ answers, Normalized σ) ∧
  ∀ ρ : PSubst, Normalized ρ → ∃ σ ∈ answers, Covers q ρ σ

theorem identity_normalized : Normalized (Substitution.identity : PSubst) :=
  fun v => .var v

inductive Constructor : PTerm → Prop where
  | var (v) : Constructor (.var v)
  | atom (a) : Constructor (.atom a)
  | pair {a b} : Constructor a → Constructor b → Constructor (pair a b)
  | other (id n : Nat) (args : Fin n → PTerm) : (∀ i, Constructor (args i)) → Constructor (.free (.other id n) args)
  | comm (f : Nat) {a b} : Constructor a → Constructor b → Constructor (.comm f a b)
  | ac (f : Nat) {a b} : Constructor a → Constructor b → Constructor (.ac f a b)

theorem constructor_subst_normal {t : PTerm} (ht : Constructor t)
    (σ : PSubst) (hσ : Normalized σ) : Normal (σ.apply t) := by
  induction ht with
  | var v => exact hσ v
  | atom a => exact .atom a
  | pair ha hb ia ib =>
    simpa only [Substitution.apply, subst_pair] using Normal.pair ia ib
  | ac f ha hb ia ib => exact .ac f ia ib
  | comm f ha hb ia ib => exact .comm f ia ib
  | other id n args hn ih => exact .other id n _ ih

theorem constructor_variants_complete (q : List PTerm)
    (hq : ∀ t ∈ q, Constructor t) : CompleteVariants q [Substitution.identity] := by
  constructor
  · intro σ h; simpa using List.mem_singleton.mp h ▸ identity_normalized
  · intro ρ hρ
    refine ⟨Substitution.identity, by simp, ρ, hρ, ?_, ?_⟩
    · intro v _; rfl
    · intro t ht
      rw [Substitution.apply_identity,
        normal_fixed (constructor_subst_normal (hq t ht) _ hρ),
        normal_fixed (by simpa using constructor_subst_normal (hq t ht) _ identity_normalized)]

def projection (first : Bool) (t : PTerm) : PTerm := if first then fst t else snd t

@[simp] theorem subst_projection (first : Bool) (t : PTerm) (σ : Variable → PTerm) :
    (projection first t).subst σ = projection first (t.subst σ) := by
  cases first <;> rfl

@[simp] theorem normalize_projection (first : Bool) (t : PTerm) :
    normalize (projection first t) = project first (normalize t) := by
  cases first <;> rfl

def splitSubst (x a b : Variable) (hx : x.sort = .msg)
    (ha : a.sort = .msg) (hb : b.sort = .msg) : PSubst :=
  Substitution.binding x (pair (.var a) (.var b))
    (hx ▸ pair_sorted (ha ▸ HasSort.var a) (hb ▸ HasSort.var b))

theorem split_normalized (x a b : Variable) (hx : x.sort = .msg)
    (ha : a.sort = .msg) (hb : b.sort = .msg) : Normalized (splitSubst x a b hx ha hb) := by
  intro v
  by_cases h : v = x
  · subst v; simp only [splitSubst, Substitution.binding_image_self]; exact .pair (.var _) (.var _)
  · simp only [splitSubst, Substitution.binding_image_other _ _ _ _ h]; exact .var _

/-- Simultaneous parameter binding, so occurrences of a or b inside the image
of the other parameter are preserved rather than recursively substituted. -/
def parameters (a b : Variable) (l r : PTerm) (hl : HasSort l a.sort)
    (hr : HasSort r b.sort) : PSubst where
  image := fun v => if v = a then l else if v = b then r else .var v
  support := [a, b]
  outside := by intro v h; simp only [List.mem_cons, not_or] at h; simp [h.1, h.2]
  sorted := by intro v; split; next h => subst v; exact hl
               split; next h => subst v; exact hr
               exact .var _

theorem normal_pair_children {args : Fin 2 → PTerm} (h : Normal (.free .pair args)) :
    Normal (args 0) ∧ Normal (args 1) := by
  cases h with | pair ha hb => exact ⟨ha, hb⟩

end TamarinAlgebra.Pairing
