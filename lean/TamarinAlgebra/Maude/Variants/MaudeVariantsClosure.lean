import TamarinAlgebra.Variants.Check.VariantClosed

/-!
# A family closed by descent is a complete set of variants

What a folding variant search has to establish about the family it returns,
stated on the rewrite relation alone, without any unifier, matcher or
reducer. A member is a substitution normal on the variables of the query
together with values that the instantiated query *reduces* to; the values
need not be normal. The family is *closed by descent* when

* some member subsumes the identity on the variables of the query;
* whenever an instance of a member keeps the member's images normal but some
  instantiated value is still reducible, that value takes a rewrite step
  after which the instantiated values reduce to an instance of a member with
  the same images.

The descent is on the rewrite heights of the instantiated values, so on a
range-restricted canonical presentation every normal substitution is
explained by a member (`hits`), and the substitutions of the members are a
complete set of variants of the query (`reply`): the conclusion of
`VariantCertificate.accepted_reply`. The step a member takes need not be the
step a given rewrite path takes, nor be at a most general narrowing
successor: a search may redirect a successor to another one whose unifier is
more general on the variables of the term, as Maude's unifier filter does.
-/
namespace TamarinAlgebra.MaudeVariantsClosure
open Rewriting VariantJoin MaudeOperations ReferenceVariantFrontier TupleNarrowingFrontier
variable {s : Signature} {n : Nat} {rules : List (Equation s)} {query : Fin n → Term s}

/-- A member: normal on the keys, and the instantiated query reduces to the
values. -/
def Reached (rules : List (Equation s)) (query : Fin n → Term s) (p : Point s n) : Prop :=
  (∀ k : Key (keysOf query), Normal (ruleRoot rules) (p.assignment.image k.val)) ∧
    ∀ i, Reduces (ruleRoot rules) (p.assignment.apply (query i)) (p.value i)

/-- The instance by `δ` of the member `p` takes a rewrite step in one value,
after which the values reduce to an instance of a member with the same
images on the keys. -/
def Descends (rules : List (Equation s)) (query : Fin n → Term s) (members : List (Point s n))
    (p : Point s n) (δ : Substitution s) : Prop :=
  ∃ j u, StepModulo (ruleRoot rules) (δ.apply (p.value j)) u ∧
    ∃ m ∈ members, ∃ δ' : Substitution s,
      (∀ k : Key (keysOf query),
        EquivB (δ.apply (p.assignment.image k.val)) (δ'.apply (m.assignment.image k.val))) ∧
      ∀ i, Reduces (ruleRoot rules) (replace (fun i => δ.apply (p.value i)) j u i) (δ'.apply (m.value i))

/-- A family closed by descent. -/
structure Closed (rules : List (Equation s)) (query : Fin n → Term s) (members : List (Point s n)) :
    Prop where
  reached : ∀ p ∈ members, Reached rules query p
  start : ∃ m ∈ members, ∃ θ : Substitution s,
    ∀ k : Key (keysOf query), EquivB (.var k.val) (θ.apply (m.assignment.image k.val))
  descends : ∀ p ∈ members, ∀ δ : Substitution s,
    (∀ k : Key (keysOf query), Normal (ruleRoot rules) (δ.apply (p.assignment.image k.val))) →
    (¬ ∀ i, Normal (ruleRoot rules) (δ.apply (p.value i))) → Descends rules query members p δ

private theorem sum_strict {a b : Fin n → Nat} (le : ∀ i, a i ≤ b i) (j : Fin n) (lt : a j < b j) :
    (List.ofFn a).sum < (List.ofFn b).sum := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := b),List.sum_cons,List.sum_cons]
    cases j using Fin.cases with
    | zero => exact Nat.add_lt_add_of_lt_of_le lt (FoldingNarrowing.sum_mono (fun i => le i.succ))
    | succ k => exact Nat.add_lt_add_of_le_of_lt (le 0) (ih (fun i => le i.succ) k lt)

/-- An instance of a member whose instantiated values are normal gives the
normal forms of the instance of the query. -/
theorem endpoint (canonical : CanonicalPresentation (ruleRoot rules)) (p : Point s n)
    (reached : ∀ i, Reduces (ruleRoot rules) (p.assignment.apply (query i)) (p.value i))
    (ρ δ : Substitution s) (out : Fin n → Term s)
    (forms : ∀ i, NormalForm (ruleRoot rules) (ρ.apply (query i)) (out i))
    (input : ∀ k : Key (keysOf query), EquivB (ρ.image k.val) (δ.apply (p.assignment.image k.val)))
    (normal : ∀ i, Normal (ruleRoot rules) (δ.apply (p.value i))) (i : Fin n) :
    EquivB (out i) (δ.apply (p.value i)) := by
  have agree (v) (hv : (query i).Occurs v) : EquivB (ρ.image v) ((δ.compose p.assignment).image v) :=
    input ⟨v,(observed query v).mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hv⟩⟩
  have source : EquivB (ρ.apply (query i)) (δ.apply (p.assignment.apply (query i))) := by
    rw [← Substitution.apply_compose]
    exact (query i).subst_equiv _ _ agree
  have red := (Reduces.basis source).trans (SpecializedFresh.reduces_subst rules δ (reached i))
  obtain ⟨w,l,r⟩ := canonical.confluent (forms i).1 red
  exact (normal_reduces_equiv l (forms i).2.1).trans
    (normal_reduces_equiv r (normal i)).symm

section
variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- On a range-restricted canonical presentation a family closed by descent
explains every normal substitution: its images on the keys and the normal
forms of the instantiated query are an instance of a member. -/
theorem hits (bound : ReferenceReduction.Bound rules) (canonical : CanonicalPresentation (ruleRoot rules))
    {members : List (Point s n)} (closed : Closed rules query members)
    (ρ : Substitution s) (norm : Normalized (ruleRoot rules) ρ) (out : Fin n → Term s)
    (forms : ∀ i, NormalForm (ruleRoot rules) (ρ.apply (query i)) (out i)) :
    ∃ p ∈ members, ∃ δ, Fits (p.row (keysOf query)) (fun i => ρ.image i.val) out δ := by
  let keys := keysOf query
  let height := ReductionHeight.height bound canonical.terminating
  have go (k : Nat) : ∀ p ∈ members, ∀ δ : Substitution s,
      (∀ i : Key keys, EquivB (ρ.image i.val) (δ.apply (p.assignment.image i.val))) →
      (List.ofFn fun i => height (δ.apply (p.value i))).sum = k →
      ∃ q ∈ members, ∃ η, Fits (q.row keys) (fun i => ρ.image i.val) out η := by
    induction k using Nat.strongRecOn with
    | ind k smaller =>
      intro p hp δ inputs rank
      have hn (i : Key keys) : Normal (ruleRoot rules) (δ.apply (p.assignment.image i.val)) :=
        (normal_equiv _ (inputs i)).mp (norm i.val)
      by_cases done : ∀ i, Normal (ruleRoot rules) (δ.apply (p.value i))
      · exact ⟨p,hp,δ,⟨inputs,endpoint canonical p (closed.reached p hp).2 ρ δ out forms inputs done⟩⟩
      · obtain ⟨j,u,step,m,hm,δ',agree,reach⟩ := closed.descends p hp δ hn done
        have each (i) : height (δ'.apply (m.value i)) ≤
            height (replace (fun k => δ.apply (p.value k)) j u i) :=
          ReductionHeight.reduces bound canonical.terminating (reach i)
        have strict : height (δ'.apply (m.value j)) < height (δ.apply (p.value j)) :=
          Nat.lt_of_le_of_lt (by simpa [replace] using each j) (ReductionHeight.step bound _ step)
        have less : (List.ofFn fun i => height (δ'.apply (m.value i))).sum <
            (List.ofFn fun i => height (δ.apply (p.value i))).sum := by
          apply sum_strict _ j strict
          intro i
          by_cases same : i = j
          · exact same ▸ Nat.le_of_lt strict
          · simpa [replace,same] using each i
        exact smaller _ (rank ▸ less) m hm δ' (fun i => (inputs i).trans (agree i)) rfl
  obtain ⟨first,hfirst,θ,image⟩ := closed.start
  apply go _ first hfirst (ρ.compose θ) _ rfl
  intro i
  rw [Substitution.apply_compose]
  exact (image i).subst ρ.image

/-- On a range-restricted canonical presentation whose variables are normal,
the substitutions of a family closed by descent are a complete set of
variants of the query, each with exactly its substitution on the observed
variables: the conclusion of `VariantCertificate.accepted_reply`. -/
theorem reply (bound : ReferenceReduction.Bound rules) (canonical : CanonicalPresentation (ruleRoot rules))
    (vars : Normalized (ruleRoot rules) Substitution.identity)
    {members : List (Point s n)} (closed : Closed rules query members) :
    ∃ rows, VariantReply (ruleRoot rules) (List.ofFn query) [] rows ∧ rows.length = members.length ∧
      ∀ pair ∈ (members.map (·.assignment)).zip rows, ∀ v, Observed (List.ofFn query) v →
        pair.2.subst.image v = pair.1.image v := by
  let keys := keysOf query
  let r := ReferenceReduction.reducer rules bound canonical
  let ref := fun p : Point s n => VariantCertificate.reference r query p.assignment
  let points := members.map ref
  have formed (c) (hc : c ∈ points) : VariantCertificate.Formed rules query c := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact ⟨(closed.reached p hp).1,fun _ => (r.correct _).normalForm⟩
  have sound (c) (hc : c ∈ points) : VariantSaturation.Sound rules query c :=
    VariantCertificate.sound_member vars c (formed c hc)
  have hits' (ρ : Substitution s) (norm : Normalized (ruleRoot rules) ρ) (out : Fin n → Term s)
      (forms : ∀ i, NormalForm (ruleRoot rules) (ρ.apply (query i)) (out i)) :
      ∃ c ∈ points, ∃ δ, Fits (c.row keys) (fun i => ρ.image i.val) out δ := by
    obtain ⟨p,hp,δ,fit⟩ := hits bound canonical closed ρ norm out forms
    refine ⟨ref p,List.mem_map_of_mem hp,δ,⟨fit.inputs,fun i => ?_⟩⟩
    have value := fit.values i
    change EquivB (out i) (δ.apply (p.value i)) at value
    change EquivB (out i) (δ.apply (r.reduce (p.assignment.apply (query i))))
    have nf := (r.correct (p.assignment.apply (query i))).normalForm
    obtain ⟨w,l,rr⟩ := canonical.confluent ((closed.reached p hp).2 i) nf.1
    have back : Reduces (ruleRoot rules) (p.value i) (r.reduce (p.assignment.apply (query i))) :=
      l.trans (.basis (normal_reduces_equiv rr nf.2.1).symm)
    have quiet : Normal (ruleRoot rules) (δ.apply (p.value i)) :=
      (normal_equiv _ value).mp (forms i).2.1
    exact value.trans (normal_reduces_equiv
      (SpecializedFresh.reduces_subst rules δ back) quiet)
  have complete := VariantSaturation.complete_of_points vars points sound hits'
  have answer : VariantReply (ruleRoot rules) (List.ofFn query) [] (points.map (Point.answer · keys)) :=
    VariantReply.ofCanonical r vars complete (by
      intro a ha
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨fun v hv => (p.answer keys).subst.outside v
        (fun hm => hv ((observed query v).mp hm)),by simp,by simp⟩)
  refine ⟨points.map (Point.answer · keys),answer,by simp [points],?_⟩
  intro pair hpair v hv
  rw [List.map_map,List.zip_map'] at hpair
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hpair
  have key : v ∈ keys := (observed query v).mpr hv
  change (((ref p).row keys).project (fun k => (ref p).assignment.sorted k.val)).image v = _
  rw [((ref p).row keys).project_key (fun k => (ref p).assignment.sorted k.val) ⟨v,key⟩]
  rfl

end

end TamarinAlgebra.MaudeVariantsClosure
