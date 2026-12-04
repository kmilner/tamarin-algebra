import TamarinAlgebra.Spec.Rewriting

/-!
# Variants: what a correct family is

A `Variant` of a query (a list of terms) is a substitution with a list of
values. It is sound (`Variant.Sound`) when the substitution is normal and each
value is a normal form of the instantiated query term. A family is
`CompleteVariants` when every member is sound and every normal substitution
`ρ`, with any normal forms of the query under `ρ`, is covered by a member
(`Variant.Covers`): one normal `δ` gives, modulo B, the images of `ρ` on the
query's variables (`Observed`) and the given normal forms from the member,
without another reduction.

`Variant.Safe` (which variables a member may introduce) and
`Variant.Reconstructible` (normalizing the instantiated query again gives the
member's values modulo B) are the further conditions of a variant reply
(`MaudeOperations.VariantReply`). `Aligned` (`Spec/Rewriting.lean`) relates two
lists position by position.

`VariantCertificate.sites` counts the positions of a term that are not
variables and `VariantCertificate.idle` tells a variable slot; the work limit
of the variant check (`Spec/VariantCheck.lean`) is stated with them.
-/

namespace TamarinAlgebra.Rewriting
variable {sig : Signature}

def Observed (query : List (Term sig)) (v : Variable) : Prop :=
  ∃ t ∈ query, t.Occurs v

/-- Values are part of the answer, so soundness checks the actual candidate
output rather than silently replacing it with a reference normalizer. -/
structure Variant (sig : Signature) where
  subst : Substitution sig
  values : List (Term sig)

def Variant.Sound (root : Root sig) (query : List (Term sig)) (answer : Variant sig) : Prop :=
  Normalized root answer.subst ∧
    Aligned (fun t u => NormalForm root (answer.subst.apply t) u) query answer.values

/-- A substitution-only adapter re-normalizes each observation. Every choice
of normal values must recover the certified tuple modulo B. This obligation
is local to the returned arm and does not require global confluence. -/
def Variant.Reconstructible (root : Root sig) (query : List (Term sig)) (answer : Variant sig) : Prop :=
  ∀ values, Aligned (fun t u => NormalForm root (answer.subst.apply t) u) query values →
    Aligned EquivB values answer.values

/-- One shared instantiation covers input variables AND all value components.
In particular the instantiated variant values are not normalized again. -/
def Variant.Covers (root : Root sig) (query : List (Term sig))
    (ρ : Substitution sig) (normalValues : List (Term sig)) (answer : Variant sig) : Prop :=
  ∃ δ : Substitution sig, Normalized root δ ∧
    (∀ v, Observed query v → EquivB (ρ.image v) (δ.apply (answer.subst.image v))) ∧
    Aligned (fun actual value => EquivB actual (δ.apply value)) normalValues answer.values

def CompleteVariants (root : Root sig) (query : List (Term sig))
    (answers : List (Variant sig)) : Prop :=
  (∀ answer ∈ answers, answer.Sound root query) ∧
  ∀ ρ, Normalized root ρ → ∀ values,
    Aligned (fun t u => NormalForm root (ρ.apply t) u) query values →
    ∃ answer ∈ answers, answer.Covers root query ρ values

/-- Every returned value and every visible substitution image may retain a
query variable or introduce a name fresh for the caller. A witness used only
in values has its own freshness obligation. -/
structure Variant.Safe (query : List (Term sig)) (avoid : List Variable) (answer : Variant sig) : Prop where
  domain : ∀ v, ¬ Observed query v → answer.subst.image v = .var v
  ranges : ∀ v, Observed query v → ∀ w, (answer.subst.image v).Occurs w →
    Observed query w ∨ w ∉ avoid
  values : ∀ t ∈ answer.values, ∀ w, t.Occurs w → Observed query w ∨ w ∉ avoid

end TamarinAlgebra.Rewriting

namespace TamarinAlgebra.VariantCertificate
open Rewriting
variable {s : Signature} {n : Nat} {rules : List (Equation s)} {query : Fin n → Term s}

theorem mapM_some_source {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    exact fun _ hy => nomatch hy
  | cons a as ih =>
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases tail : as.mapM f with
      | none => simp [ha,tail] at h
      | some bs =>
        simp [ha,tail] at h
        subst ys
        intro y hy
        rcases List.mem_cons.mp hy with rfl | later
        · exact ⟨a,List.mem_cons_self,ha⟩
        · obtain ⟨x,hx,e⟩ := ih tail y later
          exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

section
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- A slot whose query term is a variable holds the image of that variable.
A narrowing step there makes that image reducible, so the slot has no
admissible successor. -/
def idle : Term s → Bool
  | .var _ => true
  | _ => false

/-- The number of positions of a term that are not variables. -/
def sites : Term s → Nat
  | .var _ => 0
  | .atom _ => 1
  | .free _ xs => 1 + (List.ofFn fun i => sites (xs i)).sum
  | .comm _ a b => 1 + sites a + sites b
  | .ac _ a b => 1 + sites a + sites b

end
end TamarinAlgebra.VariantCertificate
