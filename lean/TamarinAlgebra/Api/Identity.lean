import TamarinAlgebra.Api.Variants
import TamarinAlgebra.Variants.Narrowing.CompleteNarrowing
import TamarinAlgebra.Rewrite.NormalAlgebra
import TamarinAlgebra.Match.MatchRows

/-! # The identity variant

`identity_row` finds, in a variant reply of a typed query on a canonical
presentation, the member that covers the identity: its substitution sends the
query's variables to distinct variables of the same sorts (`ρ`), its values
are normal forms of the query renamed by `ρ`, and a substitution `δ` that
undoes `ρ` on the query's variables turns them into the normal forms of the
query, modulo B. It is the coverage clause of a complete family
(`CompleteVariants`) for the identity substitution, which is normalized on a
canonical presentation (`TableNarrowing.variablesNormal`), and for normal forms
of the query, which exist (`NormalAlgebra.canonical_reply`). -/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting MaudeOperations

/-- A typed term that denotes a variable is that variable. -/
theorem denote_eq_var {S : TamarinAlgebra.Theory.Signature} {t : Term} {w : Variable}
    (h : denote S t = some (.var w)) : t = .var w.id w.sort := by
  cases t with
  | var id s =>
    simp only [denote, Option.some.injEq, TamarinAlgebra.Term.var.injEq] at h
    subst h
    rfl
  | name id s => simp [denote] at h
  | app f args =>
    obtain ⟨k, wid, ys, _, _, happ⟩ := denote_app h
    exfalso
    unfold SessionWire.app at happ
    split at happ
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
      obtain ⟨g, _, hg⟩ := happ
      split at hg <;> simp at hg
    split at happ
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
      obtain ⟨g, _, hg⟩ := happ
      split at hg <;> simp at hg
    split at happ
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at happ
      obtain ⟨g, _, hg⟩ := happ
      split at hg <;> simp at hg
    · cases happ

theorem hasSort_var {sig : Signature} {w : Variable} {s : SortId}
    (h : HasSort (sig := sig) (.var w) s) : Subsort w.sort s := by
  generalize e : (TamarinAlgebra.Term.var w : TamarinAlgebra.Term sig) = t at h
  induction h with
  | var v =>
    cases e
    exact .refl _
  | widen _ sub ih => exact (ih e).trans sub
  | _ => cases e

theorem subsort_antisymm {a b : SortId} (h : Subsort a b) (k : Subsort b a) : a = b := by
  cases h <;> cases k <;> rfl

theorem equivB_var {sig : Signature} {v : Variable} {t : TamarinAlgebra.Term sig}
    (h : EquivB (.var v) t) : t = .var v := by
  have hv := (ReferenceMatching.isVariable_iff v t).mpr h
  cases t with
  | var w =>
    simp only [ReferenceMatching.isVariable, beq_iff_eq] at hv
    rw [hv]
  | _ => simp [ReferenceMatching.isVariable] at hv

theorem subst_eq_var {sig : Signature} {σ : Variable → TamarinAlgebra.Term sig} {t : TamarinAlgebra.Term sig}
    {v : Variable} (h : t.subst σ = .var v) : ∃ w, t = .var w ∧ σ w = .var v := by
  cases t with
  | var w => exact ⟨w, rfl, h⟩
  | _ => simp [TamarinAlgebra.Term.subst] at h

theorem aligned_imp {α β : Type} {P Q : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, P x y → Q x y) → Aligned P xs ys → Aligned Q xs ys
  | [], [], _, _ => trivial
  | x :: _, y :: _, imp, ⟨p, h⟩ =>
    ⟨imp x List.mem_cons_self y p, aligned_imp (fun x' hx => imp x' (List.mem_cons_of_mem _ hx)) h⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

section
variable {sig : Signature} {R : Root sig} (canonical : CanonicalPresentation R)
include canonical

/-- Every list of terms has normal forms. -/
theorem exists_normalForms : ∀ q : List (TamarinAlgebra.Term sig), ∃ ns, Aligned (NormalForm R) q ns
  | [] => ⟨[], trivial⟩
  | t :: q => by
    obtain ⟨u, reply⟩ := NormalAlgebra.canonical_reply canonical t
    obtain ⟨ns, h⟩ := exists_normalForms q
    exact ⟨u :: ns, reply.normalForm, h⟩

/-- Normal forms are unique modulo B, so a property of one choice modulo B
holds for every choice. -/
theorem normalForms_equiv (δ : Substitution sig) :
    ∀ {q ns ns₀ vs : List (TamarinAlgebra.Term sig)}, Aligned (NormalForm R) q ns → Aligned (NormalForm R) q ns₀ →
      Aligned (fun n u => EquivB n (δ.apply u)) ns₀ vs → Aligned (fun n u => EquivB n (δ.apply u)) ns vs
  | [], [], [], [], _, _, _ => trivial
  | t :: q, n :: ns, n₀ :: ns₀, u :: vs, ⟨hn, h⟩, ⟨hn₀, h₀⟩, ⟨e, hv⟩ => by
    obtain ⟨w, reply⟩ := NormalAlgebra.canonical_reply canonical t
    exact ⟨((reply.unique n hn).trans (reply.unique n₀ hn₀).symm).trans e, normalForms_equiv δ h h₀ hv⟩
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | [], [], [], _ :: _, _, _, h | _ :: _, _ :: _, _ :: _, [], _, _, h => h.elim

end

/-- In a variant reply of the typed query `ts` on a canonical presentation,
with rows `rows` that denote it, some row covers the identity: its
substitution sends each variable of `ts` to a variable of the same sort, by a
renaming `ρ` that is injective on them; its values denote normal forms of the
query renamed by `ρ`; and a substitution `δ` that undoes `ρ` on the variables
of `ts` turns them into every choice of normal forms of the query, modulo B. -/
theorem identity_row {T : Theory} {R : Problem T.Sig} (canonical : CanonicalPresentation (ruleRoot R))
    {ts : List Term} {q : List (TamarinAlgebra.Term T.Sig)} (hq : ts.mapM T.denote = some q)
    {rows : List Variant} {rows' : List (Rewriting.Variant T.Sig)} (al : Aligned T.DenotesVariant rows rows')
    (vr : VariantReply (ruleRoot R) q [] rows') :
    ∃ a ∈ rows, ∃ (ρ : Variable → Variable) (vs : List (TamarinAlgebra.Term T.Sig)) (δ : Substitution T.Sig),
      (∀ v ∈ Term.varsArgs ts, (ρ v).sort = v.sort ∧ a.subst.image v = .var (ρ v).id (ρ v).sort ∧
        δ.image (ρ v) = .var v) ∧
      (∀ v ∈ Term.varsArgs ts, ∀ w ∈ Term.varsArgs ts, ρ v = ρ w → v = w) ∧
      a.values.mapM T.denote = some vs ∧
      Aligned (fun t u => NormalForm (ruleRoot R) (t.subst fun v => .var (ρ v)) u) q vs ∧
      ∀ ns, Aligned (NormalForm (ruleRoot R)) q ns → Aligned (fun n u => EquivB n (δ.apply u)) ns vs := by
  have hq' : denoteArgs T.signature ts = some q := by rw [denoteArgs_eq]; exact hq
  have observed : ∀ v, Observed q v ↔ v ∈ Term.varsArgs ts := denoteArgs_occurs ts q hq'
  obtain ⟨ns₀, h₀⟩ := exists_normalForms canonical q
  have h₀' : Aligned (fun t u => NormalForm (ruleRoot R) (Substitution.identity.apply t) u) q ns₀ :=
    aligned_imp (fun t _ u nf => by rwa [Substitution.apply_identity]) h₀
  obtain ⟨r, hr, δ, _, images, vals⟩ :=
    vr.complete.2 Substitution.identity (TableNarrowing.variablesNormal canonical) ns₀ h₀'
  -- on an observed variable, `δ` undoes the image of `r`, which is a variable
  have back : ∀ v, Observed q v → ∃ w, r.subst.image v = .var w ∧ δ.image w = .var v := fun v ov =>
    subst_eq_var (equivB_var (images v ov))
  let ρ : Variable → Variable := fun v => match r.subst.image v with
    | .var w => w
    | _ => v
  have hρ : ∀ v, Observed q v → r.subst.image v = .var (ρ v) ∧ δ.image (ρ v) = .var v := by
    intro v ov
    obtain ⟨w, hw, hδ⟩ := back v ov
    have e : ρ v = w := by simp only [ρ, hw]
    rw [e]
    exact ⟨hw, hδ⟩
  obtain ⟨a, ha, den, hvs⟩ := aligned_mem_left al r hr
  refine ⟨a, ha, ρ, r.values, δ, fun v hv => ?_, fun v hv w hw e => ?_, hvs, ?_, fun ns hns => ?_⟩
  · obtain ⟨hr', hδ⟩ := hρ v ((observed v).mpr hv)
    have up := hasSort_var (hr' ▸ r.subst.sorted v)
    have down := hasSort_var (hδ ▸ δ.sorted (ρ v))
    refine ⟨subsort_antisymm up down, denote_eq_var (S := T.signature) ?_, hδ⟩
    rw [← hr']
    exact den v
  · have := (hρ v ((observed v).mpr hv)).2
    rw [e, (hρ w ((observed w).mpr hw)).2] at this
    exact (TamarinAlgebra.Term.var.inj this).symm
  · refine aligned_imp (fun t ht u nf => ?_) (vr.complete.1 r hr).2
    have same : r.subst.apply t = t.subst fun v => .var (ρ v) :=
      TamarinAlgebra.Term.subst_eq_of_agree _ _ t fun v occ => (hρ v ⟨t, ht, occ⟩).1
    rwa [← same]
  · exact normalForms_equiv canonical δ hns h₀ vals

end TamarinAlgebra.Api
