import TamarinAlgebra.Spec.Unification

/-!
# Rewriting modulo B

A theory supplies a root relation (`Root`); for a finite table of rules it is
`ruleRoot`: an instance of the left side of a rule rewrites to the same
instance of its right side, one substitution per application.

* `Step`: one rewrite at any position. `StepModulo`: a step between
  rearrangements modulo B. A rearrangement alone is no step.
* `Normal`: no `StepModulo` applies. `Reduces`: the reflexive, transitive and
  congruent closure of `StepModulo` and `EquivB`.
* `NormalForm root input result`: `input` reduces to `result`, `result` is
  normal and has every sort `input` has.
* `Normalized`: a substitution whose images are all normal.

Two definitions used by the statements about reduction:
`ReferenceReduction.Bound` (range restriction: every variable of a right side
occurs in its left side) and `CheckedReduction.Within rules n t` (every rewrite
path from `t` has fewer than `n` steps).

Supplying rules grants no termination, confluence or finite variant property;
where a statement needs them it says so (`Spec/MaudeOperations.lean`).

The lemmas after the definitions (`Aligned.length` to `normal_join_equiv`)
are proved facts about them, for a client to cite.
-/

namespace TamarinAlgebra.Rewriting
variable {sig : Signature}

/-- Positional correspondence, including equal lengths and repeated entries. -/
def Aligned {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ Aligned r as bs
  | _, _ => False

abbrev Root (sig : Signature) := Term sig → Term sig → Prop

/-- Declarative finite rule tables; rule variables are bound locally to an
application, independently of the variables of the term being rewritten. -/
def ruleRoot (rules : List (Equation sig)) : Root sig := fun a b =>
  ∃ r ∈ rules, ∃ σ : Substitution sig, a = σ.apply r.lhs ∧ b = σ.apply r.rhs

/-- One genuine rewrite, at any depth. B rearrangement is separate so an
identity B step does not make every term count as reducible. -/
inductive Step (root : Root sig) : Term sig → Term sig → Prop where
  | root {a b} : root a b → Step root a b
  | free (f : sig.FreeSym) (args : Fin (sig.arity f) → Term sig)
      (i : Fin (sig.arity f)) {u} : Step root (args i) u →
      Step root (.free f args) (.free f (fun j => if j = i then u else args j))
  | comm_left (f : sig.CSym) {a b} (c) : Step root a b → Step root (.comm f a c) (.comm f b c)
  | comm_right (f : sig.CSym) (c) {a b} : Step root a b → Step root (.comm f c a) (.comm f c b)
  | ac_left (f : sig.ACSym) {a b} (c) : Step root a b → Step root (.ac f a c) (.ac f b c)
  | ac_right (f : sig.ACSym) (c) {a b} : Step root a b → Step root (.ac f c a) (.ac f c b)

/-- A rewrite may be exposed by reassociation or commutation anywhere. -/
def StepModulo (root : Root sig) (a b : Term sig) : Prop :=
  ∃ a' b', EquivB a a' ∧ Step root a' b' ∧ EquivB b' b

def Normal (root : Root sig) (t : Term sig) : Prop := ∀ u, ¬ StepModulo root t u

inductive Reduces (root : Root sig) : Term sig → Term sig → Prop where
  | basis {a b} : EquivB a b → Reduces root a b
  | step {a b} : StepModulo root a b → Reduces root a b
  | trans {a b c} : Reduces root a b → Reduces root b c → Reduces root a c
  | free (f : sig.FreeSym) (a b : Fin (sig.arity f) → Term sig)
      (h : ∀ i, Reduces root (a i) (b i)) : Reduces root (.free f a) (.free f b)
  | comm (f : sig.CSym) {a b c d} : Reduces root a c → Reduces root b d →
      Reduces root (.comm f a b) (.comm f c d)
  | ac (f : sig.ACSym) {a b c d} : Reduces root a c → Reduces root b d →
      Reduces root (.ac f a b) (.ac f c d)

/-- The reference semantics imposes no algorithm or canonical B ordering. -/
def NormalForm (root : Root sig) (input result : Term sig) : Prop :=
  Reduces root input result ∧ Normal root result ∧
    ∀ s, HasSort input s → HasSort result s

def Normalized (root : Root sig) (σ : Substitution sig) : Prop :=
  ∀ v, Normal root (σ.image v)

/-! ## Lemmas

Proved facts about the definitions above, for a client to cite.

* `Aligned`: equal lengths (`Aligned.length`), membership on either side
  (`mem_left`, `mem_right`), weakening (`mono`, `imp`), existence
  (`of_forall`), reversal (`flip`), composition (`comp`, `zip3`), maps
  (`map_iff`), appends (`append`, `split`) and `List.mapM` (`mapM_iff`,
  `of_mapM`).
* `Normal` and `Reduces`: normality is invariant modulo B (`normal_equiv`),
  the arguments of a normal term are normal (`normal_free_child`,
  `normal_comm_children`, `normal_ac_children`), a reduction from a normal term
  is an equality modulo B (`normal_reduces_equiv`), and two normal terms with a
  common reduct are equal modulo B (`normal_join_equiv`). -/

namespace Aligned
variable {α β γ : Type} {r r' : α → β → Prop}

theorem length : ∀ {xs : List α} {ys : List β}, Aligned r xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) (length h)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem mem_left : ∀ {xs : List α} {ys : List β}, Aligned r xs ys → ∀ y ∈ ys, ∃ x ∈ xs, r x y
  | [], [], _, _, hy => (List.not_mem_nil hy).elim
  | x :: _, _ :: _, ⟨hxy, h⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨w, hw, p⟩ := mem_left h z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, p⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem mem_right : ∀ {xs : List α} {ys : List β}, Aligned r xs ys → ∀ x ∈ xs, ∃ y ∈ ys, r x y
  | [], [], _, _, hx => (List.not_mem_nil hx).elim
  | _ :: _, y :: _, ⟨hxy, h⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨w, hw, p⟩ := mem_right h z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, p⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- Weakening, for the members of the two lists. -/
theorem imp : ∀ {xs : List α} {ys : List β},
    (∀ x ∈ xs, ∀ y ∈ ys, r x y → r' x y) → Aligned r xs ys → Aligned r' xs ys
  | [], [], _, _ => trivial
  | x :: _, y :: _, h, ⟨p, t⟩ =>
    ⟨h x List.mem_cons_self y List.mem_cons_self p,
      imp (fun x' hx y' hy => h x' (List.mem_cons_of_mem _ hx) y' (List.mem_cons_of_mem _ hy)) t⟩
  | [], _ :: _, _, t => t.elim
  | _ :: _, [], _, t => t.elim

theorem mono (h : ∀ x y, r x y → r' x y) {xs : List α} {ys : List β} (t : Aligned r xs ys) :
    Aligned r' xs ys :=
  imp (fun x _ y _ => h x y) t

theorem of_forall : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, r x y) → ∃ ys : List β, Aligned r xs ys
  | [], _ => ⟨[], trivial⟩
  | x :: _, h => by
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, t⟩ := of_forall fun x' hx => h x' (List.mem_cons_of_mem _ hx)
    exact ⟨y :: ys, hy, t⟩

theorem flip : ∀ {xs : List α} {ys : List β}, Aligned r xs ys → Aligned (fun y x => r x y) ys xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨p, t⟩ => ⟨p, flip t⟩
  | [], _ :: _, t => t.elim
  | _ :: _, [], t => t.elim

/-- Composition through a middle list. -/
theorem comp {s : β → γ → Prop} : ∀ {xs : List α} {ys : List β} {zs : List γ},
    Aligned r xs ys → Aligned s ys zs → Aligned (fun x z => ∃ y, r x y ∧ s y z) xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨p, t⟩, ⟨q, u⟩ => ⟨⟨_, p, q⟩, comp t u⟩
  | [], _ :: _, _, t, _ => t.elim
  | _ :: _, [], _, t, _ => t.elim
  | _, [], _ :: _, _, u => u.elim
  | _, _ :: _, [], _, u => u.elim

/-- Two lists aligned with a third are aligned with each other. -/
theorem zip3 {P : α → β → Prop} {Q : γ → β → Prop} {W : α → γ → Prop}
    (hW : ∀ x y z, P x y → Q z y → W x z) {xs : List α} {ys : List β} {zs : List γ}
    (t : Aligned P xs ys) (u : Aligned Q zs ys) : Aligned W xs zs :=
  (t.comp u.flip).mono fun x z ⟨y, p, q⟩ => hW x y z p q

theorem map_iff {δ ε : Type} {f : δ → α} {g : ε → β} : ∀ {xs : List δ} {ys : List ε},
    Aligned r (xs.map f) (ys.map g) ↔ Aligned (fun x y => r (f x) (g y)) xs ys
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => and_congr_right fun _ => map_iff
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl

theorem append : ∀ {xs₁ : List α} {ys₁ : List β} {xs₂ : List α} {ys₂ : List β},
    Aligned r xs₁ ys₁ → Aligned r xs₂ ys₂ → Aligned r (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨p, t⟩, h => ⟨p, append t h⟩
  | [], _ :: _, _, _, t, _ => t.elim
  | _ :: _, [], _, _, t, _ => t.elim

/-- A correspondence with an appended list splits at the length of its first
part. -/
theorem split : ∀ (ys₁ : List β) {ys₂ : List β} {xs : List α}, Aligned r xs (ys₁ ++ ys₂) →
    Aligned r (xs.take ys₁.length) ys₁ ∧ Aligned r (xs.drop ys₁.length) ys₂
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, [], h => h.elim
  | _ :: ys₁, _, _ :: _, h => ⟨⟨h.1, (split ys₁ h.2).1⟩, (split ys₁ h.2).2⟩

theorem mapM_iff {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys ↔ Aligned (fun x y => f x = some y) xs ys
  | [], [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => h.elim⟩
  | x :: xs, ys => by
    rw [List.mapM_cons]
    cases hx : f x with
    | none =>
      cases ys with
      | nil => exact ⟨fun h => (nomatch h), fun h => h.elim⟩
      | cons => exact ⟨fun h => (nomatch h), fun h => nomatch h.1.symm.trans hx⟩
    | some y =>
      cases hr : xs.mapM f with
      | none =>
        cases ys with
        | nil => exact ⟨fun h => (nomatch h), fun h => h.elim⟩
        | cons => exact ⟨fun h => (nomatch h), fun h => nomatch (mapM_iff.2 h.2).symm.trans hr⟩
      | some ys' =>
        cases ys with
        | nil => exact ⟨fun h => (nomatch h), fun h => h.elim⟩
        | cons y' ys =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
            List.cons.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨hx, mapM_iff.1 hr⟩
          · rintro ⟨e, t⟩
            exact ⟨Option.some.inj (hx.symm.trans e), Option.some.inj (hr.symm.trans (mapM_iff.2 t))⟩

theorem of_mapM {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) :
    Aligned (fun x y => f x = some y) xs ys :=
  mapM_iff.1 h

end Aligned

/-- Normality is invariant modulo B. -/
theorem normal_equiv (root : Root sig) {a b : Term sig} (h : EquivB a b) :
    Normal root a ↔ Normal root b := by
  constructor
  · intro hn u ⟨a', b', ha, hs, hb⟩
    exact hn u ⟨a', b', h.trans ha, hs, hb⟩
  · intro hn u ⟨a', b', ha, hs, hb⟩
    exact hn u ⟨a', b', h.symm.trans ha, hs, hb⟩

theorem normal_free_child {R : Root sig} (f : sig.FreeSym) (xs : Fin (sig.arity f) → Term sig)
    (hn : Normal R (.free f xs)) (i : Fin (sig.arity f)) : Normal R (xs i) := by
  intro u ⟨a, b, ha, hs, _⟩
  let ys := fun j => if j = i then a else xs j
  have he : EquivB (.free f xs) (.free f ys) := .free _ _ _ (by
    intro j; by_cases h : j = i
    · subst j; simpa [ys] using ha
    · simpa [ys, h] using (EquivB.refl (xs j)))
  have step : Step R (ys i) b := by simpa [ys] using hs
  exact hn _ ⟨_, _, he, .free f ys i step, .refl _⟩

theorem normal_ac_children {R : Root sig} (f : sig.ACSym) {a b : Term sig}
    (h : Normal R (.ac f a b)) : Normal R a ∧ Normal R b :=
  ⟨fun _ ⟨_, _, he, hs, _⟩ => h _ ⟨_, _, .ac_congr f he (.refl b), .ac_left f b hs, .refl _⟩,
   fun _ ⟨_, _, he, hs, _⟩ => h _ ⟨_, _, .ac_congr f (.refl a) he, .ac_right f a hs, .refl _⟩⟩

theorem normal_comm_children {R : Root sig} (f : sig.CSym) {a b : Term sig}
    (h : Normal R (.comm f a b)) : Normal R a ∧ Normal R b :=
  ⟨fun _ ⟨_, _, he, hs, _⟩ => h _ ⟨_, _, .comm_congr f he (.refl b), .comm_left f b hs, .refl _⟩,
   fun _ ⟨_, _, he, hs, _⟩ => h _ ⟨_, _, .comm_congr f (.refl a) he, .comm_right f a hs, .refl _⟩⟩

/-- Any reduction starting at an irreducible term consists solely of B-equivalences.
This does not require confluence or termination of the rule table. -/
theorem normal_reduces_equiv {R : Root sig} {t u : Term sig} (h : Reduces R t u) :
    Normal R t → EquivB t u := by
  induction h with
  | basis h => exact fun _ => h
  | step h => exact fun hn => False.elim (hn _ h)
  | trans h k ih ik =>
    intro hn; have he := ih hn
    exact he.trans (ik ((normal_equiv _ he).mp hn))
  | free f a b _ ih => exact fun hn => .free f a b (fun i => ih i (normal_free_child _ _ hn i))
  | comm f _ _ ih ik =>
    exact fun hn => .comm_congr f
      (ih (normal_comm_children f hn).1) (ik (normal_comm_children f hn).2)
  | ac f _ _ ih ik =>
    exact fun hn => .ac_congr f
      (ih (normal_ac_children f hn).1) (ik (normal_ac_children f hn).2)

/-- Two normal terms with a common reduct are equal modulo B. -/
theorem normal_join_equiv {R : Root sig} {a b w : Term sig} (ha : Normal R a) (hb : Normal R b)
    (h₁ : Reduces R a w) (h₂ : Reduces R b w) : EquivB a b :=
  (normal_reduces_equiv h₁ ha).trans (normal_reduces_equiv h₂ hb).symm

end TamarinAlgebra.Rewriting

namespace TamarinAlgebra.ReferenceReduction
open Rewriting
variable {s : Signature}

def Bound (rules : List (Equation s)) : Prop :=
  ∀ r ∈ rules, ∀ v, r.rhs.Occurs v → r.lhs.Occurs v

end TamarinAlgebra.ReferenceReduction

namespace TamarinAlgebra.CheckedReduction
open Rewriting
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
variable {rs : List (Equation s)} (bound : ReferenceReduction.Bound rs)
include bound

/-- Every rewrite path from this input has strictly fewer than the given
number of genuine steps. This uses the semantic relation modulo C/AC. -/
def Within (rules : Problem s) : Nat → Term s → Prop
  | 0,_ => False
  | n+1,t => ∀ u, StepModulo (ruleRoot rules) t u → Within rules n u

end TamarinAlgebra.CheckedReduction
