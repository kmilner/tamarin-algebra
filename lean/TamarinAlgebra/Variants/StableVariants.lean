import TamarinAlgebra.Rewrite.RootExclusion
import TamarinAlgebra.Core.ACRepresentation
import TamarinAlgebra.Core.Cancellation

/-! A stable term remains normal after *every normalized substitution*.
Rule-table head exclusions compose with this property under constructors.
At AC heads, exclusion applies to every possible regrouping of the factors. -/
namespace TamarinAlgebra.Rewriting.StableVariants
open ConstructorVariants
variable {s : Signature} {R : Root s}

def Stable (R : Root s) (t : Term s) : Prop :=
  ∀ ρ : Substitution s, Normalized R ρ → Normal R (ρ.apply t)

theorem constructors (rules : List (Equation s)) (apps : ∀ r ∈ rules, Application r.lhs)
    (t : Term s) (absent : ∀ h ∈ operators t, h ∉ ruleHeads rules) :
    Stable (ruleRoot rules) t := (constructor_normal rules apps).2 t absent

/-- A narrow variable stays a leaf when no operator can return its sort or a
subsort. It may become an atom or another variable under substitution. -/
theorem narrow_leaf (v : Variable) (ρ : Substitution s)
    (hf : ∀ f, ¬ Subsort (s.outputSort f) v.sort)
    (hc : ∀ f, ¬ Subsort (s.cSort f) v.sort)
    (ha : ∀ f, ¬ Subsort (s.acSort f) v.sort) :
    ¬ Application (ρ.image v) := by
  have sorted := Term.rootSort_le (ρ.sorted v)
  cases e : ρ.image v with
  | var | atom => exact id
  | free f _ => exact False.elim (hf f (by simpa only [e, Term.rootSort] using sorted))
  | comm f _ _ => exact False.elim (hc f (by simpa only [e, Term.rootSort] using sorted))
  | ac f _ _ => exact False.elim (ha f (by simpa only [e, Term.rootSort] using sorted))

section AC
variable [DecidableEq s.ACSym]
open ACRepresentation

theorem flatten_apply (f : s.ACSym) (t : Term s) (ρ : Substitution s) :
    flatten f (ρ.apply t) = (flatten f t).flatMap (fun u => flatten f (ρ.apply u)) := by
  induction t with
  | ac g a b ia ib =>
    by_cases eq : f = g
    · subst g
      change flatten f (.ac f _ _) = _
      simp only [flatten, ite_true, List.flatMap_append]
      exact congrArg (fun l => l ++ _) ia |>.trans (congrArg (_ ++ ·) ib)
    · simp [Substitution.apply, Term.subst, flatten, eq]
  | var | atom | comm | free => simp [flatten]

/-- Every active rule at this head is represented, and every requested code
in its row is the head of a rigid factor of the rule pattern. -/
def Buckets (rules : List (Equation s)) (f : s.ACSym) (code : Head s → UInt64)
    (rows : Array (Array UInt64)) : Prop :=
  ∀ r ∈ rules, head r.lhs = .ac f → ∃ row ∈ rows, ∀ k ∈ row, k ≠ 0 →
    ∃ t ∈ flatten f r.lhs, RootExclusion.required code t = k

end AC

/-- Each symbolic replacement characterizes all normal results, uniformly
in the caller substitution. No right-side variable escapes the query. -/
structure Representative (R : Root s) (t n : Term s) : Prop where
  normal : ∀ ρ : Substitution s, Normalized R ρ → NormalForm R (ρ.apply t) (ρ.apply n)
  unique : ∀ ρ : Substitution s, Normalized R ρ → ∀ u, NormalForm R (ρ.apply t) u → EquivB u (ρ.apply n)
  variables : ∀ v, n.Occurs v → t.Occurs v

theorem stableRepresentative {t : Term s} (hs : Stable R t) : Representative R t t :=
  ⟨fun ρ hn => ⟨.basis (.refl _), hs ρ hn, fun _ h => h⟩,
   fun ρ hn _ nf => (normal_reduces_equiv nf.1 (hs ρ hn)).symm, fun _ h => h⟩

/-- One normalized substitution explains all components of the returned tuple,
including repeated inputs and variables shared across transformed values. -/
theorem tuple (rules : List (Equation s)) (apps : ∀ r ∈ rules, Application r.lhs)
    (q : List (Term s)) (n : Term s → Term s)
    (cert : ∀ t ∈ q, Representative (ruleRoot rules) t (n t)) (avoid : List Variable) :
    let answer : Variant s := ⟨.identity, q.map n⟩
    CompleteVariants (ruleRoot rules) q [answer] ∧ answer.Safe q avoid ∧
      answer.Reconstructible (ruleRoot rules) q := by
  have idn := (constructor_normal rules apps).1
  have sound : (Variant.mk Substitution.identity (q.map n)).Sound (ruleRoot rules) q := by
    refine ⟨idn, aligned_map _ q n ?_⟩
    intro t ht
    simpa using (cert t ht).normal .identity idn
  refine ⟨⟨fun a ha => (List.mem_singleton.mp ha) ▸ sound, ?_⟩, ?_, ?_⟩
  · intro ρ hn values aligned
    exact ⟨_, List.mem_singleton_self _, ρ, hn, fun _ _ => .refl _,
      aligned.map_right n (fun t ht u hu => (cert t ht).unique ρ hn u hu)⟩
  · refine ⟨fun _ _ => rfl, fun _ hv _ hw => Or.inl (hw ▸ hv), ?_⟩
    intro t ht w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact Or.inl ⟨_,ha,(cert a ha).variables _ hw⟩
  · intro values aligned
    apply aligned.map_right n
    intro t ht u hu
    simpa using (cert t ht).unique .identity idn u hu

end TamarinAlgebra.Rewriting.StableVariants
