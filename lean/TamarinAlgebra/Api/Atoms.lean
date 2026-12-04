import TamarinAlgebra.Api
import TamarinAlgebra.Core.Algebra

/-! # Renaming the names of a table's signature

`TableAmbient.sig ⟨ds, A⟩` has the symbols of the declarations `ds`, the
names `A` of a packet and every ambient name. A map of names that keeps sorts
carries terms, substitutions and problems between two such signatures with the
same declarations (`AtomMap`). With a map back that undoes it on the target
(`fg`) and on the terms of a problem (`fixed`), complete sets of unifiers and
of matches carry over: this is how the answers of the unifier, stated over the
names of the query, become answers over every name. -/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting

/-- The signature of a table with declarations `ds` and names `A`. -/
abbrev Amb (ds : List Whole.Decl) (A : List (UInt64 × SortId)) : Signature := TableAmbient.sig ⟨ds, A⟩

/-- A map of names that keeps their sorts. -/
structure AtomMap (ds : List Whole.Decl) (A B : List (UInt64 × SortId)) where
  map : (Amb ds A).Atom → (Amb ds B).Atom
  sort : ∀ a, (Amb ds B).atomSort (map a) = (Amb ds A).atomSort a

namespace AtomMap
variable {ds : List Whole.Decl} {A B C : List (UInt64 × SortId)}

def term (f : AtomMap ds A B) : TamarinAlgebra.Term (Amb ds A) → TamarinAlgebra.Term (Amb ds B)
  | .var v => .var v
  | .atom a => .atom (f.map a)
  | .free g args => .free g fun i => term f (args i)
  | .comm g a b => .comm g (term f a) (term f b)
  | .ac g a b => .ac g (term f a) (term f b)

def comp (g : AtomMap ds B C) (f : AtomMap ds A B) : AtomMap ds A C where
  map a := g.map (f.map a)
  sort a := (g.sort _).trans (f.sort a)

theorem term_comp (g : AtomMap ds B C) (f : AtomMap ds A B) (t : TamarinAlgebra.Term (Amb ds A)) :
    g.term (f.term t) = (comp g f).term t := by
  induction t with
  | var => rfl
  | atom => rfl
  | free h args ih => simp only [term]; congr; funext i; exact ih i
  | comm h a b ia ib => simp only [term]; rw [ia, ib]
  | ac h a b ia ib => simp only [term]; rw [ia, ib]

theorem term_id (f : AtomMap ds A A) (hf : ∀ a, f.map a = a) (t : TamarinAlgebra.Term (Amb ds A)) :
    f.term t = t := by
  induction t with
  | var => rfl
  | atom a => simp only [term, hf]
  | free h args ih => simp only [term]; congr; funext i; exact ih i
  | comm h a b ia ib => simp only [term]; rw [ia, ib]
  | ac h a b ia ib => simp only [term]; rw [ia, ib]

theorem term_subst (f : AtomMap ds A B) (σ : Variable → TamarinAlgebra.Term (Amb ds A))
    (t : TamarinAlgebra.Term (Amb ds A)) :
    f.term (t.subst σ) = (f.term t).subst (fun v => f.term (σ v)) := by
  induction t with
  | var => rfl
  | atom => rfl
  | free h args ih => simp only [term, TamarinAlgebra.Term.subst]; congr; funext i; exact ih i
  | comm h a b ia ib => simp only [term, TamarinAlgebra.Term.subst]; rw [ia, ib]
  | ac h a b ia ib => simp only [term, TamarinAlgebra.Term.subst]; rw [ia, ib]

theorem occurs (f : AtomMap ds A B) (t : TamarinAlgebra.Term (Amb ds A)) (v : Variable) :
    (f.term t).Occurs v ↔ t.Occurs v := by
  induction t with
  | var => exact Iff.rfl
  | atom => exact Iff.rfl
  | free h args ih => exact exists_congr fun i => ih i
  | comm h a b ia ib => exact or_congr ia ib
  | ac h a b ia ib => exact or_congr ia ib

theorem hasSort (f : AtomMap ds A B) {t : TamarinAlgebra.Term (Amb ds A)} {k : SortId}
    (h : HasSort t k) : HasSort (f.term t) k := by
  induction h with
  | var v => exact .var v
  | atom a => rw [← f.sort a]; exact .atom _
  | free g args _ ih =>
    cases g with
    | inl g => exact HasSort.free (sig := Amb ds B) (.inl g) _ ih
    | inr g => exact g.elim
  | comm g a b _ _ ia ib => exact HasSort.comm (sig := Amb ds B) g _ _ ia ib
  | ac g a b _ _ ia ib => exact HasSort.ac (sig := Amb ds B) g _ _ ia ib
  | widen _ h ih => exact .widen ih h

theorem equivB (f : AtomMap ds A B) {a b : TamarinAlgebra.Term (Amb ds A)} (h : EquivB a b) :
    EquivB (f.term a) (f.term b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ia ib => exact .trans ia ib
  | free g a b _ ih => simp only [term]; exact EquivB.free (sig := Amb ds B) g _ _ ih
  | comm_congr g _ _ ia ib => simp only [term]; exact EquivB.comm_congr (sig := Amb ds B) g ia ib
  | ac_congr g _ _ ia ib => simp only [term]; exact EquivB.ac_congr (sig := Amb ds B) g ia ib
  | comm_swap g a b => simp only [term]; exact EquivB.comm_swap (sig := Amb ds B) g _ _
  | ac_swap g a b => simp only [term]; exact EquivB.ac_swap (sig := Amb ds B) g _ _
  | ac_assoc g a b c => simp only [term]; exact EquivB.ac_assoc (sig := Amb ds B) g _ _ _

/-- A substitution with its images renamed. -/
def subst (f : AtomMap ds A B) (σ : Substitution (Amb ds A)) : Substitution (Amb ds B) where
  image v := f.term (σ.image v)
  support := σ.support
  outside v hv := by rw [σ.outside v hv]; rfl
  sorted v := f.hasSort (σ.sorted v)

theorem apply_subst (f : AtomMap ds A B) (σ : Substitution (Amb ds A)) (t : TamarinAlgebra.Term (Amb ds A)) :
    f.term (σ.apply t) = (f.subst σ).apply (f.term t) :=
  term_subst f σ.image t

/-- An equation with its sides renamed. -/
def equation (f : AtomMap ds A B) (e : Equation (Amb ds A)) : Equation (Amb ds B) :=
  ⟨f.term e.lhs, f.term e.rhs⟩

def problem (f : AtomMap ds A B) (p : Problem (Amb ds A)) : Problem (Amb ds B) := p.map f.equation

theorem problem_occurs (f : AtomMap ds A B) (p : Problem (Amb ds A)) (v : Variable) :
    (f.problem p).Occurs v ↔ p.Occurs v := by
  simp only [Problem.Occurs, problem, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
    exact ⟨e, he, by simpa only [equation, occurs] using h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa only [equation, occurs] using h⟩

theorem observed (f : AtomMap ds A B) (p : Problem (Amb ds A)) (v : Variable) :
    Matching.Observed (f.problem p) v ↔ Matching.Observed p v := by
  simp only [Matching.Observed, problem, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
    exact ⟨e, he, by simpa only [equation, occurs] using h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa only [equation, occurs] using h⟩

/-- A substitution of the target, pulled back, solves the pulled-back equation. -/
private theorem pull_apply (f : AtomMap ds A B) (g : AtomMap ds B A) (σ : Substitution (Amb ds B))
    (t : TamarinAlgebra.Term (Amb ds A))
    (fixed : g.term (f.term t) = t) : (g.subst σ).apply t = g.term (σ.apply (f.term t)) := by
  rw [apply_subst g σ (f.term t), fixed]

theorem domainRestricted (f : AtomMap ds A B) {p : Problem (Amb ds A)} {σ : Substitution (Amb ds A)}
    (h : DomainRestricted p σ) : DomainRestricted (f.problem p) (f.subst σ) := by
  intro v hv
  show f.term (σ.image v) = .var v
  rw [h v (fun o => hv ((problem_occurs f p v).mpr o))]
  rfl

section Retraction
variable (f : AtomMap ds A B) (g : AtomMap ds B A) (fg : ∀ b, f.map (g.map b) = b)
include fg

theorem term_fg (t : TamarinAlgebra.Term (Amb ds B)) : f.term (g.term t) = t := by
  rw [term_comp]
  exact term_id _ fg t

theorem completeSet {p : Problem (Amb ds A)}
    (fixed : ∀ e ∈ p, g.term (f.term e.lhs) = e.lhs ∧ g.term (f.term e.rhs) = e.rhs)
    {σs : List (Substitution (Amb ds A))} (h : CompleteSet p σs) :
    CompleteSet (f.problem p) (σs.map f.subst) := by
  constructor
  · intro σ hσ e he
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have solves := h.sound σ₀ hσ₀ e₀ he₀
    simpa only [equation, apply_subst] using f.equivB solves
  · intro ρ hρ
    have pulled : p.Solves (g.subst ρ) := by
      intro e he
      obtain ⟨fl, fr⟩ := fixed e he
      rw [pull_apply f g ρ _ fl, pull_apply f g ρ _ fr]
      exact g.equivB (hρ (f.equation e) (List.mem_map_of_mem he))
    obtain ⟨σ₀, hσ₀, δ, agree⟩ := h.covers _ pulled
    refine ⟨f.subst σ₀, List.mem_map_of_mem hσ₀, f.subst δ, fun v hv => ?_⟩
    have e := f.equivB (agree v ((problem_occurs f p v).mp hv))
    simp only [subst, term_fg f g fg] at e
    simpa only [Substitution.compose, subst, Substitution.apply, term_subst] using e

theorem matching {p : Problem (Amb ds A)}
    (fixed : ∀ e ∈ p, g.term (f.term e.lhs) = e.lhs ∧ g.term (f.term e.rhs) = e.rhs)
    {bindable : Variable → Prop} {σs : List (Substitution (Amb ds A))}
    (h : Matching.Complete p bindable σs) :
    Matching.Complete (f.problem p) bindable (σs.map f.subst) := by
  constructor
  · intro σ hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨hm, hsc⟩ := h.sound σ₀ hσ₀
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simpa only [equation, apply_subst] using f.equivB (hm e₀ he₀)
    · show f.term (σ₀.image v) = .var v
      rw [hsc v (fun o => hv ⟨(observed f p v).mpr o.1, o.2⟩)]
      rfl
  · intro ρ hρ hsc
    have pulled : Matching.Matches p (g.subst ρ) := by
      intro e he
      obtain ⟨fl, fr⟩ := fixed e he
      rw [pull_apply f g ρ _ fl, ← fr]
      exact g.equivB (hρ (f.equation e) (List.mem_map_of_mem he))
    have pulledScoped : Matching.Scoped p bindable (g.subst ρ) := by
      intro v hv
      show g.term (ρ.image v) = .var v
      rw [hsc v (fun o => hv ⟨(observed f p v).mp o.1, o.2⟩)]
      rfl
    obtain ⟨σ₀, hσ₀, agree⟩ := h.covers _ pulled pulledScoped
    refine ⟨f.subst σ₀, List.mem_map_of_mem hσ₀, fun v hv => ?_⟩
    have e := f.equivB (agree v ((observed f p v).mp hv))
    simpa only [subst, term_fg f g fg] using e

end Retraction

end AtomMap

end TamarinAlgebra.Api
