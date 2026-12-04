import TamarinAlgebra.Maude.Variants.MaudeVariantsReach

/-!
# A family closed by descent in another signature

A family over `g` that is closed by descent without the normality of its
images (`Reach`), each of whose members stands for a member of a family over
`t` and conversely (`Corr`), gives that family over `t`, whose images are
normal, closed by descent (`closed`).
-/
namespace TamarinAlgebra.MaudeVariantsTransport
open Rewriting VariantJoin MaudeOperations ReferenceVariantFrontier TupleNarrowingFrontier MaudeVariantsClosure
  MaudeVariantsReach

section
variable {t g : Signature} {rt : Root t} {rg : Root g}

private theorem step_left {r : Root t} {a a' u : Term t} (h : EquivB a a') (s : StepModulo r a' u) :
    StepModulo r a u := by
  obtain ⟨x,y,hx,hs,hy⟩ := s
  exact ⟨x,y,h.trans hx,hs,hy⟩

/-- `emb` of a substitution. -/
private def embS (B : Bridge rt rg) (δ : Substitution t) : Substitution g where
  image v := B.emb (δ.image v)
  support := δ.support
  outside v h := by rw [δ.outside v h,B.emb_var]
  sorted v := B.emb_sort (δ.sorted v)

/-- `back` of a substitution. -/
private def backS (B : Bridge rt rg) (δ : Substitution g) : Substitution t where
  image v := B.back (δ.image v)
  support := δ.support
  outside v h := by rw [δ.outside v h,B.back_var]
  sorted v := B.back_sort (δ.sorted v)

private theorem emb_apply (B : Bridge rt rg) (δ : Substitution t) (a : Term t) :
    B.emb (δ.apply a) = (embS B δ).apply (B.emb a) := B.emb_subst _ _

private theorem back_apply (B : Bridge rt rg) (δ : Substitution g) (a : Term g) :
    B.back (δ.apply a) = (backS B δ).apply (B.back a) := B.back_subst _ _

private theorem back_of (B : Bridge rt rg) {a : Term t} {b : Term g} (h : EquivB (B.emb a) b) :
    EquivB a (B.back b) := by
  have := B.back_equiv h
  rwa [B.back_emb] at this

private theorem normal_emb (B : Bridge rt rg) {a : Term t} (h : Normal rt a) : Normal rg (B.emb a) :=
  fun _ s => h _ (B.emb_step_back s)

/-- An instance by `embS δ` of a term B-equivalent to `emb a` is B-equivalent
to the `emb` of the instance of `a`. -/
private theorem inst (B : Bridge rt rg) (δ : Substitution t) {a : Term t} {b : Term g}
    (h : EquivB (B.emb a) b) : EquivB (B.emb (δ.apply a)) ((embS B δ).apply b) := by
  rw [emb_apply]
  exact h.subst _

private theorem keys_iff (B : Bridge rt rg) {n : Nat} {qT : Fin n → Term t}
    {qG : Fin n → Term g} (hq : ∀ i, EquivB (B.emb (qT i)) (qG i)) (v : Variable) :
    v ∈ keysOf qT ↔ v ∈ keysOf qG := by
  rw [observed,observed]
  constructor
  · rintro ⟨_,hm,hv⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,((hq i).occurs_iff v).mp ((B.emb_occurs _ v).mpr hv)⟩
  · rintro ⟨_,hm,hv⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,(B.emb_occurs _ v).mp (((hq i).occurs_iff v).mpr hv)⟩

end

/-- A family over `g` closed by descent without normality, whose members
correspond to those of a family over `t` with normal images, makes that family
closed by descent. -/
theorem closed {t g : Signature} {rulesT : List (Equation t)} {rulesG : List (Equation g)}
    (B : Bridge (ruleRoot rulesT) (ruleRoot rulesG)) {n : Nat} {qT : Fin n → Term t} {qG : Fin n → Term g}
    (hq : ∀ i, EquivB (B.emb (qT i)) (qG i)) {mT : List (Point t n)} {mG : List (Point g n)}
    (normal : ∀ p ∈ mT, ∀ k : Key (keysOf qT), Normal (ruleRoot rulesT) (p.assignment.image k.val))
    (there : ∀ p ∈ mT, ∃ p' ∈ mG, Corr B qT p p') (back : ∀ p' ∈ mG, ∃ p ∈ mT, Corr B qT p p')
    (reach : Reach rulesG qG mG) : Closed rulesT qT mT := by
  let key (k : Key (keysOf qT)) : Key (keysOf qG) := ⟨k.val,(keys_iff B hq k.val).mp k.property⟩
  refine ⟨fun p hp => ⟨normal p hp,fun i => ?_⟩,?_,?_⟩
  · obtain ⟨p',hp',cK,cV⟩ := there p hp
    have src : EquivB (p.assignment.apply (qT i)) (B.back (p'.assignment.apply (qG i))) := by
      rw [back_apply]
      refine EquivB.trans ?_ ((back_of B (hq i)).subst _)
      exact (qT i).subst_equiv _ _ fun v hv =>
        back_of B (cK ⟨v,(observed qT v).mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hv⟩⟩)
    exact ((Reduces.basis src).trans (B.back_reduces (reach.reached p' hp' i))).trans
      (Reduces.basis (back_of B (cV i)).symm)
  · obtain ⟨m',hm',θ,hθ⟩ := reach.start
    obtain ⟨m,hm,cK,_⟩ := back m' hm'
    refine ⟨m,hm,backS B θ,fun k => ?_⟩
    have h := B.back_equiv (hθ (key k))
    rw [B.back_var,back_apply] at h
    exact h.trans ((back_of B (cK k)).subst _).symm
  · intro p hp δ hn hv
    obtain ⟨p',hp',cK,cV⟩ := there p hp
    have hnG (k : Key (keysOf qG)) :
        Normal (ruleRoot rulesG) ((embS B δ).apply (p'.assignment.image k.val)) := by
      let kT : Key (keysOf qT) := ⟨k.val,(keys_iff B hq k.val).mpr k.property⟩
      exact (normal_equiv _ (inst B δ (cK kT))).mp (normal_emb B (hn kT))
    have hvG : ¬ ∀ i, Normal (ruleRoot rulesG) ((embS B δ).apply (p'.value i)) := by
      intro hall
      apply hv
      intro i u s
      exact hall i _ (step_left (inst B δ (cV i)).symm (B.emb_step s))
    obtain ⟨j,u,step,m',hm',δ',agree,red⟩ := reach.descends p' hp' (embS B δ) hnG hvG
    obtain ⟨m,hm,mK,mV⟩ := back m' hm'
    refine ⟨j,B.back u,B.emb_step_back (step_left (inst B δ (cV j)) step),m,hm,backS B δ',
      fun k => ?_,fun i => ?_⟩
    · have h := back_of B ((inst B δ (cK k)).trans (agree (key k)))
      rw [back_apply] at h
      exact h.trans ((back_of B (mK k)).subst _).symm
    · have rhs : EquivB (B.back (δ'.apply (m'.value i))) ((backS B δ').apply (m.value i)) := by
        rw [back_apply]
        exact ((back_of B (mV i)).subst _).symm
      have lhs : EquivB (replace (fun i => δ.apply (p.value i)) j (B.back u) i)
          (B.back (replace (fun i => (embS B δ).apply (p'.value i)) j u i)) := by
        by_cases same : i = j
        · simp only [replace,same,ite_true]
          exact .refl _
        · simp only [replace,same,ite_false]
          exact back_of B (inst B δ (cV i))
      exact ((Reduces.basis lhs).trans (B.back_reduces (red i))).trans (Reduces.basis rhs)

end TamarinAlgebra.MaudeVariantsTransport
