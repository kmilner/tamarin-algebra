import TamarinAlgebra.Core.Unification
import TamarinAlgebra.Spec.Rewriting
import TamarinAlgebra.Spec.Variants

/-!
# Facts about rewriting and variants

The definitions are in `Spec/Rewriting.lean` and `Spec/Variants.lean`. Here:
lemmas about `Aligned`, normal forms modulo B, the result type of a
normalizer that can stop early (`NormalizeResult`), and when a sound variant is
reconstructible.
-/
namespace TamarinAlgebra.Rewriting
variable {sig : Signature}

theorem aligned_map {α β : Type} (r : α → β → Prop) (xs : List α) (f : α → β)
    (h : ∀ x ∈ xs, r x (f x)) : Aligned r xs (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

theorem Aligned.map_right {α β γ : Type} {r : α → β → Prop} {s : β → γ → Prop}
    {xs : List α} {ys : List β} (h : Aligned r xs ys) (f : α → γ)
    (hs : ∀ x ∈ xs, ∀ y, r x y → s y (f x)) : Aligned s ys (xs.map f) := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys => exact ⟨hs x (by simp) y h.1,
        ih h.2 (fun z hz w hw => hs z (by simp [hz]) w hw)⟩

theorem aligned_maps {α β γ} {r : β → γ → Prop} (q : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ q, r (f a) (g a)) : Aligned r (q.map f) (q.map g) := by
  induction q with
  | nil => trivial
  | cons a _ ih => exact ⟨h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem aligned_values {α β γ η} {r : β → γ → Prop} {p : γ → η → Prop}
    (q : List α) (f : α → β) (g : α → η) (ys : List γ) (h : Aligned r (q.map f) ys)
    (k : ∀ a ∈ q, ∀ y, r (f a) y → p y (g a)) : Aligned p ys (q.map g) := by
  induction q generalizing ys with
  | nil => cases ys <;> exact h
  | cons a _ ih => cases ys with
    | nil => exact False.elim h
    | cons y ys => exact ⟨k a (by simp) y h.1, ih ys h.2 (fun b hb => k b (List.mem_cons_of_mem _ hb))⟩

theorem normal_equiv (root : Root sig) {a b : Term sig} (h : EquivB a b) :
    Normal root a ↔ Normal root b := by
  constructor
  · intro hn u ⟨a', b', ha, hs, hb⟩
    exact hn u ⟨a', b', h.trans ha, hs, hb⟩
  · intro hn u ⟨a', b', ha, hs, hb⟩
    exact hn u ⟨a', b', h.symm.trans ha, hs, hb⟩

/-- Normalizer candidates cannot report a partial reduction as complete. -/
inductive NormalizeResult (sig : Signature) where
  | complete (term : Term sig)
  | stopped (reason : StopReason) (term : Term sig)

def NormalizeResult.Correct (root : Root sig) (input : Term sig) :
    NormalizeResult sig → Prop
  | .complete result => NormalForm root input result
  | .stopped _ result => Reduces root input result

theorem Variant.reconstructible_of_unique {root : Root sig} {query : List (Term sig)} {a : Variant sig}
    (ha : a.Sound root query)
    (unique : ∀ t ∈ query, ∀ u v, NormalForm root (a.subst.apply t) u →
      NormalForm root (a.subst.apply t) v → EquivB u v) : a.Reconstructible root query := by
  intro values nf
  have stored := ha.2
  clear ha
  generalize h : a.values = vs at stored ⊢
  clear h
  induction query generalizing values vs with
  | nil => cases values <;> cases vs <;> simp_all [Aligned]
  | cons t ts ih =>
    cases values with
    | nil => exact False.elim nf
    | cons v tail =>
      cases vs with
      | nil => exact False.elim stored
      | cons w rest => exact ⟨unique t (by simp) v w nf.1 stored.1,
          ih (fun u hu => unique u (List.mem_cons_of_mem _ hu)) _ nf.2 _ stored.2⟩

theorem Variant.safe_identity (query : List (Term sig)) (avoid : List Variable) :
    (Variant.mk Substitution.identity query).Safe query avoid :=
  ⟨fun _ _ => rfl, fun _ hv _ hw => Or.inl (hw ▸ hv), fun t ht _ hw => Or.inl ⟨t, ht, hw⟩⟩

end TamarinAlgebra.Rewriting
