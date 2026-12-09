import TamarinAlgebra.Api.Rows

/-! # The stated equations of a theory

* `redundant_rules_of`, `redundant_rule`: rules whose instances reduce with a
  smaller table, and whose left sides that table already rewrites, change
  neither `Reduces` nor `Normal`. Rewriting modulo B (`StepModulo`) rewrites
  under any rearrangement of an AC product, so an AC extension rule is such a
  rule (`plain_extension`; `unit_extension` when a unit rule follows).
* `marked_redundant`: each marked rule of `Theory.builtinRules` is redundant
  over the denotations of the unmarked ones.
* `equations_builtinRules_of`: `Theory.equations` is the denotation of
  `Theory.builtinRules` followed by the user rules.
* `equations_stated`: the rules of the theory and its stated equations
  (`Theory.statedRules`, the builtin rules without the marked extension rules)
  have the same `Reduces` and `Normal`, and so has every table between them.
* `equations_stated_canonical_of`: so they share range restriction and the
  canonical presentation (from the rules to the stated equations), and the
  finite variant property, reduction replies and variant replies
  (`replies_congr`, `canonical_of_sub`).
* `rulesAgree_canonical_of`: the same of a list of rules whose rules are
  instances modulo B of the rules of the theory and of one of whose rules each
  stated equation is an instance (`Theory.rulesAgree`, checked with the
  matcher: `instanceOf_sound_of`), through `ruleRoot_of_instances`,
  `agree_of_roots`, `canonical_of_stepModulo` and `bound_of_instances`.
-/

namespace TamarinAlgebra.StatedRules
open Rewriting

/-! ## Redundant rules -/

variable {s : Signature}

/-- Every instance of the rule reduces with `E` to the same instance of its
right side, and its left side has a rewrite with `E`. -/
def Redundant (E : Problem s) (r : Equation s) : Prop :=
  (∀ σ : Substitution s, Reduces (ruleRoot E) (σ.apply r.lhs) (σ.apply r.rhs)) ∧
    ∀ σ : Substitution s, ∃ u, StepModulo (ruleRoot E) (σ.apply r.lhs) u

theorem ruleRoot_mono {E E' : Problem s} (h : ∀ e ∈ E, e ∈ E') :
    ∀ a b, ruleRoot E a b → ruleRoot E' a b
  | _, _, ⟨r, hr, σ, ha, hb⟩ => ⟨r, h r hr, σ, ha, hb⟩

theorem step_mono {R R' : Root s} (h : ∀ a b, R a b → R' a b) {a b : Term s} (st : Step R a b) :
    Step R' a b := by
  induction st with
  | root r => exact .root (h _ _ r)
  | free f args i _ ih => exact .free f args i ih
  | comm_left f c _ ih => exact .comm_left f c ih
  | comm_right f c _ ih => exact .comm_right f c ih
  | ac_left f c _ ih => exact .ac_left f c ih
  | ac_right f c _ ih => exact .ac_right f c ih

theorem stepModulo_mono {R R' : Root s} (h : ∀ a b, R a b → R' a b) {a b : Term s} :
    StepModulo R a b → StepModulo R' a b
  | ⟨a', b', e₁, st, e₂⟩ => ⟨a', b', e₁, step_mono h st, e₂⟩

theorem reduces_of_root {R : Root s} {R' : Root s} (h : ∀ a b, R a b → Reduces R' a b) :
    ∀ {a b : Term s}, Reduces R a b → Reduces R' a b := by
  have stepped : ∀ {a b : Term s}, Step R a b → Reduces R' a b := by
    intro a b st
    induction st with
    | root r => exact h _ _ r
    | free f args i _ ih =>
      refine .free f _ _ fun j => ?_
      by_cases hj : j = i
      · subst hj
        simpa using ih
      · simpa [hj] using (Reduces.basis (EquivB.refl (args j)) : Reduces R' (args j) (args j))
    | comm_left f c _ ih => exact .comm f ih (.basis (.refl c))
    | comm_right f c _ ih => exact .comm f (.basis (.refl c)) ih
    | ac_left f c _ ih => exact .ac f ih (.basis (.refl c))
    | ac_right f c _ ih => exact .ac f (.basis (.refl c)) ih
  intro a b r
  induction r with
  | basis e => exact .basis e
  | step st =>
    obtain ⟨a', b', e₁, st, e₂⟩ := st
    exact .trans (.basis e₁) (.trans (stepped st) (.basis e₂))
  | trans _ _ i₁ i₂ => exact .trans i₁ i₂
  | free f a b _ ih => exact .free f a b ih
  | comm f _ _ i₁ i₂ => exact .comm f i₁ i₂
  | ac f _ _ i₁ i₂ => exact .ac f i₁ i₂

theorem reduces_mono {R R' : Root s} (h : ∀ a b, R a b → R' a b) {a b : Term s} (r : Reduces R a b) :
    Reduces R' a b :=
  reduces_of_root (fun a b hr => .step ⟨a, b, .refl a, .root (h a b hr), .refl b⟩) r

/-- A step whose rewrites at the root can be replaced by a rewrite of `R'`
can be replaced by one. -/
theorem steps_of_root {R R' : Root s} (h : ∀ a b, R a b → ∃ u, StepModulo R' a u) :
    ∀ {a b : Term s}, Step R a b → ∃ u, StepModulo R' a u := by
  intro a b st
  induction st with
  | root r => exact h _ _ r
  | free f args i _ ih =>
    obtain ⟨_, x, y, e₁, st, _⟩ := ih
    let args' := fun j => if j = i then x else args j
    have at_i : args' i = x := by simp [args']
    refine ⟨_, .free f args', _, .free f args args' fun j => ?_, .free f args' i (at_i ▸ st), .refl _⟩
    by_cases hj : j = i
    · subst hj
      simpa [args'] using e₁
    · simpa [args', hj] using EquivB.refl (args j)
  | comm_left f c _ ih =>
    obtain ⟨_, x, y, e₁, st, _⟩ := ih
    exact ⟨_, _, _, .comm_congr f e₁ (.refl c), .comm_left f c st, .refl _⟩
  | comm_right f c _ ih =>
    obtain ⟨_, x, y, e₁, st, _⟩ := ih
    exact ⟨_, _, _, .comm_congr f (.refl c) e₁, .comm_right f c st, .refl _⟩
  | ac_left f c _ ih =>
    obtain ⟨_, x, y, e₁, st, _⟩ := ih
    exact ⟨_, _, _, .ac_congr f e₁ (.refl c), .ac_left f c st, .refl _⟩
  | ac_right f c _ ih =>
    obtain ⟨_, x, y, e₁, st, _⟩ := ih
    exact ⟨_, _, _, .ac_congr f (.refl c) e₁, .ac_right f c st, .refl _⟩

theorem redundant_mono {E E' : Problem s} (h : ∀ e ∈ E, e ∈ E') {r : Equation s} (red : Redundant E r) :
    Redundant E' r :=
  ⟨fun σ => reduces_mono (ruleRoot_mono h) (red.1 σ),
    fun σ => (red.2 σ).imp fun _ st => stepModulo_mono (ruleRoot_mono h) st⟩

/-- A table `R` whose rules are those of `E` or redundant over `E` has the
reductions and normal forms of `E`. -/
theorem redundant_rules_of {E R : Problem s} (sub : ∀ e ∈ E, e ∈ R)
    (red : ∀ r ∈ R, r ∈ E ∨ Redundant E r) :
    (∀ a b, Reduces (ruleRoot R) a b ↔ Reduces (ruleRoot E) a b) ∧
      ∀ t, Normal (ruleRoot R) t ↔ Normal (ruleRoot E) t := by
  refine ⟨fun a b => ⟨reduces_of_root ?_, reduces_mono (ruleRoot_mono sub)⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨r, hr, σ, rfl, rfl⟩
    rcases red r hr with hE | hred
    · exact .step ⟨_, _, .refl _, .root ⟨r, hE, σ, rfl, rfl⟩, .refl _⟩
    · exact hred.1 σ
  · exact fun hn u st => hn u (stepModulo_mono (ruleRoot_mono sub) st)
  · intro hn u ⟨a', b', e₁, st, _⟩
    have root : ∀ a b, ruleRoot R a b → ∃ u, StepModulo (ruleRoot E) a u := by
      rintro _ _ ⟨r, hr, σ, rfl, rfl⟩
      rcases red r hr with hE | hred
      · exact ⟨_, _, _, .refl _, .root ⟨r, hE, σ, rfl, rfl⟩, .refl _⟩
      · exact hred.2 σ
    obtain ⟨v, x, y, e₁', st', e₂'⟩ := steps_of_root root st
    exact hn v ⟨x, y, .trans e₁ e₁', st', e₂'⟩

/-- A rule whose every instance reduces with `E` to the same instance of its
right side, and whose left side `E` already rewrites, changes neither the
reductions nor the normal forms of `E`. -/
theorem redundant_rule {E : Problem s} {r : Equation s}
    (reach : ∀ σ : Substitution s, Reduces (ruleRoot E) (σ.apply r.lhs) (σ.apply r.rhs))
    (reducible : ∀ σ : Substitution s, ∃ u, StepModulo (ruleRoot E) (σ.apply r.lhs) u) :
    (∀ a b, Reduces (ruleRoot (r :: E)) a b ↔ Reduces (ruleRoot E) a b) ∧
      ∀ t, Normal (ruleRoot (r :: E)) t ↔ Normal (ruleRoot E) t :=
  redundant_rules_of (fun _ h => List.mem_cons_of_mem _ h) fun e he => by
    rcases List.mem_cons.mp he with rfl | h
    · exact .inr ⟨reach, reducible⟩
    · exact .inl h

/-- The AC extension of a rule `f(a, b) → r` of `E` rewrites with `E`:
`f(a, f(b, c))` is `f(f(a, b), c)` modulo B. -/
theorem extension_step {E : Problem s} {f : s.ACSym} {a b r : Term s} (mem : ⟨.ac f a b, r⟩ ∈ E)
    (σ : Substitution s) (c : Term s) :
    StepModulo (ruleRoot E) (.ac f (σ.apply a) (.ac f (σ.apply b) c)) (.ac f (σ.apply r) c) :=
  ⟨_, _, .symm (.ac_assoc f _ _ c), .ac_left f c (.root ⟨_, mem, σ, rfl, rfl⟩), .refl _⟩

/-- A unit rule `f(v, z) → v` of `E` with a ground `z` removes `z` from a
product. -/
theorem unit_step {E : Problem s} {f : s.ACSym} {v : Variable} {z : Term s} (mem : ⟨.ac f (.var v) z, .var v⟩ ∈ E)
    (ground : ∀ ρ, z.subst ρ = z) {t : Term s} (sorted : HasSort t v.sort) :
    StepModulo (ruleRoot E) (.ac f z t) t := by
  have bound : ∀ w u, (w, u) ∈ [(v, t)] → HasSort u w.sort := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro _ _ ⟨rfl, rfl⟩
    exact sorted
  let τ := Substitution.fromBindings [(v, t)] bound
  have hv : τ.image v = t := by simp [τ, Substitution.fromBindings, Substitution.lookupBinding]
  refine ⟨.ac f t z, t, .ac_swap f z t, .root ⟨_, mem, τ, ?_, ?_⟩, .refl t⟩
  · simp only [Substitution.apply, Term.subst, ground, hv]
  · simp only [Substitution.apply, Term.subst, hv]

/-- The AC extension `f(a, f(b, c)) → f(r, c)` of a rule `f(a, b) → r` of `E`
is redundant over `E`. -/
theorem plain_extension {E : Problem s} {f : s.ACSym} {a b c r : Term s} (mem : ⟨.ac f a b, r⟩ ∈ E) :
    Redundant E ⟨.ac f a (.ac f b c), .ac f r c⟩ :=
  ⟨fun σ => .step (extension_step mem σ (σ.apply c)), fun σ => ⟨_, extension_step mem σ (σ.apply c)⟩⟩

/-- The AC extension `f(a, f(i, w)) → w` of a rule `f(a, i) → o` of `E` with
a ground right side, followed by a unit rule `f(v, o) → v` of `E`, is
redundant over `E`. -/
theorem unit_extension {E : Problem s} {f : s.ACSym} {a i o : Term s} {v w : Variable} (sort : w.sort = v.sort)
    (ground : ∀ ρ, o.subst ρ = o) (mem : ⟨.ac f a i, o⟩ ∈ E) (unit : ⟨.ac f (.var v) o, .var v⟩ ∈ E) :
    Redundant E ⟨.ac f a (.ac f i (.var w)), .var w⟩ := by
  have first := fun σ : Substitution s => extension_step mem σ (σ.image w)
  have o_fixed : ∀ σ : Substitution s, σ.apply o = o := fun σ => ground σ.image
  refine ⟨fun σ => .trans (.step (first σ)) (.step ?_), fun σ => ⟨_, first σ⟩⟩
  rw [o_fixed]
  exact unit_step unit ground (sort ▸ σ.sorted w)

/-! ## What carries over -/

section Transfer
open MaudeOperations

/-- Two roots with the same `Reduces` and `Normal` have the same normal
forms, reduction replies, complete families and variant replies: those
definitions mention the root through `Reduces` and `Normal` only. -/
theorem replies_congr {R₁ R₂ : Root s} (hR : ∀ a b, Reduces R₁ a b ↔ Reduces R₂ a b)
    (hN : ∀ t, Normal R₁ t ↔ Normal R₂ t) :
    (∀ t u, ReductionReply R₁ t u ↔ ReductionReply R₂ t u) ∧
      (FiniteVariantProperty R₁ ↔ FiniteVariantProperty R₂) ∧
      ∀ q avoid rows, VariantReply R₁ q avoid rows ↔ VariantReply R₂ q avoid rows := by
  have eR : Reduces R₁ = Reduces R₂ := funext fun a => funext fun b => propext (hR a b)
  have eN : Normal R₁ = Normal R₂ := funext fun t => propext (hN t)
  have eNF : NormalForm R₁ = NormalForm R₂ := by
    funext i r
    simp only [NormalForm, eR, eN]
  have eNz : Normalized R₁ = Normalized R₂ := by
    funext σ
    simp only [Normalized, eN]
  have eSound : Variant.Sound R₁ = Variant.Sound R₂ := by
    funext q a
    simp only [Variant.Sound, eNF, eNz]
  have eRec : Variant.Reconstructible R₁ = Variant.Reconstructible R₂ := by
    funext q a
    simp only [Variant.Reconstructible, eNF]
  have eCov : Variant.Covers R₁ = Variant.Covers R₂ := by
    funext q ρ vs a
    simp only [Variant.Covers, eNz]
  have eCV : CompleteVariants R₁ = CompleteVariants R₂ := by
    funext q rows
    simp only [CompleteVariants, eSound, eNz, eNF, eCov]
  refine ⟨fun t u => ⟨fun ⟨nf, un⟩ => ⟨?_, ?_⟩, fun ⟨nf, un⟩ => ⟨?_, ?_⟩⟩, ?_, fun q avoid rows =>
    ⟨fun ⟨c, n, sf, r⟩ => ⟨?_, n, sf, ?_⟩, fun ⟨c, n, sf, r⟩ => ⟨?_, n, sf, ?_⟩⟩⟩
  all_goals first
    | rwa [← eNF] | rwa [eNF] | rwa [← eCV] | rwa [eCV] | rwa [← eRec] | rwa [eRec]
    | simp only [FiniteVariantProperty, eCV]

/-- A smaller root with the same `Reduces` is a canonical presentation when
the larger one is: its steps are steps of the larger one. -/
theorem canonical_of_sub {R₁ R₂ : Root s} (sub : ∀ a b, R₁ a b → R₂ a b)
    (hR : ∀ a b, Reduces R₁ a b ↔ Reduces R₂ a b) (c : CanonicalPresentation R₂) :
    CanonicalPresentation R₁ where
  terminating := Subrelation.wf (fun h => stepModulo_mono sub h) c.terminating
  confluent h₁ h₂ :=
    let ⟨w, a, b⟩ := c.confluent ((hR _ _).1 h₁) ((hR _ _).1 h₂)
    ⟨w, (hR _ _).2 a, (hR _ _).2 b⟩
  sortPreserving st k hs := c.sortPreserving (stepModulo_mono sub st) k hs

end Transfer

/-! ## Tables whose rules are instances of each other modulo B -/

section Instances
open MaudeOperations

/-- A step whose rewrites at the root are steps modulo B of `R'` is one. -/
theorem stepModulo_of_root {R R' : Root s} (h : ∀ a b, R a b → StepModulo R' a b) :
    ∀ {a b : Term s}, Step R a b → StepModulo R' a b := by
  intro a b st
  induction st with
  | root r => exact h _ _ r
  | free f args i _ ih =>
    obtain ⟨x, y, e₁, st, e₂⟩ := ih
    refine ⟨.free f (fun j => if j = i then x else args j), .free f (fun j => if j = i then y else args j),
      .free f _ _ fun j => ?_, ?_, .free f _ _ fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa using e₁
      · simpa [hj] using EquivB.refl (args j)
    · have := Step.free (root := R') f (fun j => if j = i then x else args j) i (u := y) (by simpa using st)
      have e : (fun j => if j = i then y else (fun j => if j = i then x else args j) j) =
          (fun j => if j = i then y else args j) := by
        funext j; by_cases hj : j = i <;> simp [hj]
      rwa [e] at this
    · by_cases hj : j = i
      · subst hj; simpa using e₂
      · simpa [hj] using EquivB.refl (args j)
  | comm_left f c _ ih =>
    obtain ⟨x, y, e₁, st, e₂⟩ := ih
    exact ⟨_, _, .comm_congr f e₁ (.refl c), .comm_left f c st, .comm_congr f e₂ (.refl c)⟩
  | comm_right f c _ ih =>
    obtain ⟨x, y, e₁, st, e₂⟩ := ih
    exact ⟨_, _, .comm_congr f (.refl c) e₁, .comm_right f c st, .comm_congr f (.refl c) e₂⟩
  | ac_left f c _ ih =>
    obtain ⟨x, y, e₁, st, e₂⟩ := ih
    exact ⟨_, _, .ac_congr f e₁ (.refl c), .ac_left f c st, .ac_congr f e₂ (.refl c)⟩
  | ac_right f c _ ih =>
    obtain ⟨x, y, e₁, st, e₂⟩ := ih
    exact ⟨_, _, .ac_congr f (.refl c) e₁, .ac_right f c st, .ac_congr f (.refl c) e₂⟩

theorem stepModulo_of_root' {R R' : Root s} (h : ∀ a b, R a b → StepModulo R' a b)
    {a b : Term s} : StepModulo R a b → StepModulo R' a b
  | ⟨_, _, e₁, st, e₂⟩ =>
    let ⟨x, y, f₁, st', f₂⟩ := stepModulo_of_root h st
    ⟨x, y, e₁.trans f₁, st', f₂.trans e₂⟩

/-- `p` is an instance of `r` modulo B: one substitution for both sides. -/
def InstanceModB (p r : Equation s) : Prop :=
  ∃ θ : Substitution s, EquivB (θ.apply r.lhs) p.lhs ∧ EquivB (θ.apply r.rhs) p.rhs

/-- A rewrite with a rule that is an instance modulo B of a rule of `R` is a
step modulo B of `R`. -/
theorem ruleRoot_of_instances {P R : Problem s} (h : ∀ p ∈ P, ∃ r ∈ R, InstanceModB p r) :
    ∀ a b, ruleRoot P a b → StepModulo (ruleRoot R) a b := by
  rintro _ _ ⟨p, hp, σ, rfl, rfl⟩
  obtain ⟨r, hr, θ, hl, hrr⟩ := h p hp
  refine ⟨(Substitution.compose σ θ).apply r.lhs, (Substitution.compose σ θ).apply r.rhs, ?_,
    .root ⟨r, hr, _, rfl, rfl⟩, ?_⟩
  · rw [Substitution.apply_compose]; exact (hl.subst σ.image).symm
  · rw [Substitution.apply_compose]; exact hrr.subst σ.image

/-- A root `P` whose steps are steps modulo B of `R`, and that makes every step
of `E` modulo B, has the `Reduces` and `Normal` of `R` when `E` has them. -/
theorem agree_of_roots {R E P : Root s} (sub : ∀ a b, P a b → StepModulo R a b)
    (cover : ∀ a b, E a b → StepModulo P a b)
    (hR : ∀ a b, Reduces E a b ↔ Reduces R a b) (hN : ∀ t, Normal E t ↔ Normal R t) :
    (∀ a b, StepModulo P a b → StepModulo R a b) ∧
    (∀ a b, Reduces P a b ↔ Reduces R a b) ∧ (∀ t, Normal P t ↔ Normal R t) := by
  have toR : ∀ a b, StepModulo P a b → StepModulo R a b := fun _ _ => stepModulo_of_root' sub
  have toP : ∀ a b, StepModulo E a b → StepModulo P a b := fun _ _ => stepModulo_of_root' cover
  refine ⟨toR, fun a b => ⟨fun r => ?_, fun r => ?_⟩, fun t => ⟨fun n => ?_, fun n u st => n u (toR _ _ st)⟩⟩
  · exact reduces_of_root (fun a b h => .step (sub a b h)) r
  · exact reduces_of_root (fun a b h => .step (cover a b h)) ((hR a b).2 r)
  · exact (hN t).1 fun u st => n u (toP _ _ st)

/-- A root whose steps modulo B are steps of a canonical presentation with the
same `Reduces` is one. -/
theorem canonical_of_stepModulo {R₁ R₂ : Root s} (sub : ∀ a b, StepModulo R₁ a b → StepModulo R₂ a b)
    (hR : ∀ a b, Reduces R₁ a b ↔ Reduces R₂ a b) (c : CanonicalPresentation R₂) :
    CanonicalPresentation R₁ where
  terminating := Subrelation.wf (fun h => sub _ _ h) c.terminating
  confluent h₁ h₂ :=
    let ⟨w, a, b⟩ := c.confluent ((hR _ _).1 h₁) ((hR _ _).1 h₂)
    ⟨w, (hR _ _).2 a, (hR _ _).2 b⟩
  sortPreserving st k hs := c.sortPreserving (sub _ _ st) k hs

/-- Instances modulo B of range-restricted rules are range restricted. -/
theorem bound_of_instances {P R : Problem s} (h : ∀ p ∈ P, ∃ r ∈ R, InstanceModB p r)
    (b : ReferenceReduction.Bound R) : ReferenceReduction.Bound P := by
  intro p hp v hv
  obtain ⟨r, hr, θ, hl, hrr⟩ := h p hp
  have hv' : (θ.apply r.rhs).Occurs v := (hrr.occurs_iff v).2 hv
  obtain ⟨x, hx, hw⟩ := Substitution.occurs_in_image θ r.rhs v hv'
  have back : ∀ t : Term s, t.Occurs x → (θ.apply t).Occurs v := by
    intro t
    induction t with
    | var n => intro h; cases h; exact hw
    | atom => intro h; exact h.elim
    | free f args ih => intro ⟨i, hi⟩; exact ⟨i, ih i hi⟩
    | comm _ _ _ ia ib | ac _ _ _ ia ib =>
      intro h; rcases h with h | h
      · exact Or.inl (ia h)
      · exact Or.inr (ib h)
  exact (hl.occurs_iff v).1 (back _ (b r hr x hx))

end Instances

end TamarinAlgebra.StatedRules

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting StatedRules

/-! ## The builtin rules of the decoder -/

/-- `TotalUnifyWire.app`, with its private symbol lookup written as
`SessionWire.symbol`, which has the same definition. -/
private def appAlt (d : Dictionary) (k id : UInt64) (children : List (TamarinAlgebra.Term d.sig)) :
    Option (TamarinAlgebra.Term d.sig) := do
  if k == 2 then
    let f ← SessionWire.symbol d.decls 2 id
    if h : children.length = d.sig.arity f then
      return .free f fun i => children.get ⟨i.val,h.symm ▸ i.isLt⟩
    else none
  else if k == 3 then
    let f ← SessionWire.symbol d.decls 3 id
    let [l,r] := children | none
    return .comm f l r
  else if k == 4 then
    let f ← SessionWire.symbol d.decls 4 id
    let l :: r :: rs := children | none
    return .ac f l (ACRepresentation.fold f r rs)
  else none

private theorem app_eq_alt (d : Dictionary) (k id : UInt64) (xs : List (TamarinAlgebra.Term d.sig)) :
    TotalUnifyWire.app d k id xs = appAlt d k id xs := rfl

theorem liftTerm_fold {d : Dictionary} (f : d.sig.ACSym) (a : TamarinAlgebra.Term d.sig) (as : List (TamarinAlgebra.Term d.sig)) :
    TableAmbient.liftTerm (ACRepresentation.fold f a as) =
      ACRepresentation.fold (sig := TableAmbient.sig d) (.inl f) (TableAmbient.liftTerm a) (as.map TableAmbient.liftTerm) := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    show TamarinAlgebra.Term.ac (sig := TableAmbient.sig d) (.inl f) (TableAmbient.liftTerm a)
      (TableAmbient.liftTerm (ACRepresentation.fold f b bs)) = _
    rw [ih]
    rfl

/-- Building an application commutes with lifting into every name. -/
theorem app_lift (d : Dictionary) (k id : UInt64) (xs : List (TamarinAlgebra.Term d.sig)) :
    SessionWire.app d k id (xs.map TableAmbient.liftTerm) =
      (TotalUnifyWire.app d k id xs).map TableAmbient.liftTerm := by
  rw [app_eq_alt]
  unfold SessionWire.app appAlt
  by_cases k2 : (k == 2) = true
  · simp only [k2, ite_true, Option.bind_eq_bind]
    cases SessionWire.symbol d.decls 2 id with
    | none => rfl
    | some f =>
      by_cases len : xs.length = d.sig.arity f
      · simp only [Option.bind_some, List.length_map, len, dite_true, Option.pure_def, Option.map_some]
        show _ = some (TamarinAlgebra.Term.free (sig := TableAmbient.sig d) (.inl f) _)
        congr 2
        funext i
        simp [TableAmbient.liftTerm]
      · simp [len]
  · by_cases k3 : (k == 3) = true
    · simp only [k2, k3, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind]
      cases SessionWire.symbol d.decls 3 id with
      | none => rfl
      | some f =>
        match xs with
        | [] | [_] | _ :: _ :: _ :: _ => rfl
        | [l, r] => rfl
    · by_cases k4 : (k == 4) = true
      · simp only [k2, k3, k4, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind]
        cases SessionWire.symbol d.decls 4 id with
        | none => rfl
        | some f =>
          match xs with
          | [] | [_] => rfl
          | l :: r :: rs =>
            simp only [List.map_cons, Option.bind_some, Option.pure_def, Option.map_some]
            show _ = some (TamarinAlgebra.Term.ac (sig := TableAmbient.sig d) (.inl f) _ _)
            rw [← liftTerm_fold]
            rfl
      · simp [k2, k3, k4]

/-- The wire codes of the builtin symbols. -/
def builtinCodes : List (UInt64 × UInt64) :=
  [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3)]

theorem code_builtin {k id : UInt64} (h : (k, id) ∈ builtinCodes) (S : TamarinAlgebra.Theory.Signature) :
    (Symbol.ofCode k id).code S = some (k, id) := by
  simp only [builtinCodes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

mutual
/-- A builtin rule term as a term a user writes. -/
def toApiTerm : TamarinAlgebra.Theory.Term → Term
  | .var i => .var i.toNat .msg
  | .app k id args => .app (Symbol.ofCode k id) (toApiArgs args)

def toApiArgs : List TamarinAlgebra.Theory.Term → List Term
  | [] => []
  | t :: ts => toApiTerm t :: toApiArgs ts
end

mutual
/-- Every symbol of the term is a builtin. -/
def builtinTerm : TamarinAlgebra.Theory.Term → Bool
  | .var _ => true
  | .app k id args => decide ((k, id) ∈ builtinCodes) && builtinArgs args

def builtinArgs : List TamarinAlgebra.Theory.Term → Bool
  | [] => true
  | t :: ts => builtinTerm t && builtinArgs ts
end

mutual
theorem denote_toApi (S : TamarinAlgebra.Theory.Signature) :
    ∀ t : TamarinAlgebra.Theory.Term, builtinTerm t = true →
      denote S (toApiTerm t) = (t.denote (dictionary S)).map TableAmbient.liftTerm
  | .var i, _ => rfl
  | .app k id args, h => by
    simp only [builtinTerm, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [toApiTerm, denote, code_builtin h.1 S, denoteArgs_toApi S args h.2,
      TamarinAlgebra.Theory.Term.denote, Option.bind_eq_bind, Option.bind_some]
    cases TamarinAlgebra.Theory.Term.denoteArgs (dictionary S) args with
    | none => rfl
    | some xs => exact app_lift _ k id xs

theorem denoteArgs_toApi (S : TamarinAlgebra.Theory.Signature) :
    ∀ ts : List TamarinAlgebra.Theory.Term, builtinArgs ts = true →
      denoteArgs S (toApiArgs ts) = (TamarinAlgebra.Theory.Term.denoteArgs (dictionary S) ts).map
        (List.map TableAmbient.liftTerm)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [builtinArgs, Bool.and_eq_true] at h
    simp only [toApiArgs, denoteArgs, denote_toApi S t h.1, denoteArgs_toApi S ts h.2,
      TamarinAlgebra.Theory.Term.denoteArgs, Option.bind_eq_bind]
    cases t.denote (dictionary S) <;> cases TamarinAlgebra.Theory.Term.denoteArgs (dictionary S) ts <;> rfl
end

/-- A builtin rule over `d`, as `builtinEquations` reads it. -/
def pairDenote (d : Dictionary) (p : TamarinAlgebra.Theory.Term × TamarinAlgebra.Theory.Term) :
    Option (Equation d.sig) := do
  return ⟨← p.1.denote d, ← p.2.denote d⟩

theorem builtinEquations_eq (sig : TamarinAlgebra.Theory.Signature) (d : Dictionary) :
    sig.builtinEquations d = sig.builtinRules.mapM (pairDenote d) := rfl

theorem problem_toApi (T : Theory) :
    ∀ rules : List (TamarinAlgebra.Theory.Term × TamarinAlgebra.Theory.Term),
      (rules.all fun p => builtinTerm p.1 && builtinTerm p.2) = true →
      T.problem (rules.map fun p => (toApiTerm p.1, toApiTerm p.2)) =
        (rules.mapM (pairDenote (dictionary T.signature))).map TableAmbient.liftRules
  | [], _ => rfl
  | (l, r) :: rules, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := problem_toApi T rules h.2
    unfold Theory.problem at ih ⊢
    simp only [List.map_cons, List.mapM_cons, Theory.denote, denote_toApi _ l h.1.1, denote_toApi _ r h.1.2, ih,
      pairDenote]
    cases l.denote (dictionary T.signature) <;> cases r.denote (dictionary T.signature) <;>
      cases rules.mapM (pairDenote (dictionary T.signature)) <;> rfl

theorem builtinRules_builtin (sig : TamarinAlgebra.Theory.Signature) :
    (sig.builtinRules.all fun p => builtinTerm p.1 && builtinTerm p.2) = true := by
  unfold TamarinAlgebra.Theory.Signature.builtinRules
  cases sig.dh <;> cases sig.xor <;> cases sig.bp <;> decide

theorem builtinRules_toApi (T : Theory) :
    (T.builtinRules.map fun r => (r.1, r.2.1)) =
      T.signature.builtinRules.map fun p => (toApiTerm p.1, toApiTerm p.2) := by
  unfold Theory.builtinRules TamarinAlgebra.Theory.Signature.builtinRules
  cases T.signature.dh <;> cases T.signature.xor <;> cases T.signature.bp <;> decide

/-- The rules of a theory are the denotations of its builtin rules, as data,
followed by the user rules. -/
theorem equations_builtinRules_of (T : Theory) :
    T.equations = (do
      guard (T.rules.all fun e => !e.1.hasName && !e.2.hasName)
      T.problem ((T.builtinRules.map fun r => (r.1, r.2.1)) ++ T.rules)) := by
  have hb : T.problem (T.builtinRules.map fun r => (r.1, r.2.1)) =
      (T.signature.builtinEquations (dictionary T.signature)).map TableAmbient.liftRules := by
    rw [builtinRules_toApi, problem_toApi T _ (builtinRules_builtin _), builtinEquations_eq]
  have happ : ∀ xs ys : List (Term × Term), T.problem (xs ++ ys) =
      (do let a ← T.problem xs; let b ← T.problem ys; return a ++ b) := by
    intro xs ys
    unfold Theory.problem
    rw [List.mapM_append]
  unfold Theory.equations
  rw [happ, hb]
  cases T.signature.builtinEquations (dictionary T.signature) <;> rfl

theorem problem_append (T : Theory) (xs ys : List (Term × Term)) :
    T.problem (xs ++ ys) = (do let a ← T.problem xs; let b ← T.problem ys; return a ++ b) := by
  unfold Theory.problem
  rw [List.mapM_append]

/-! ## The marked rules -/

theorem denote_ac {S : TamarinAlgebra.Theory.Signature} {g : Symbol} {id : UInt64} (hg : g.code S = some (4, id))
    {a b : Term} {y : TamarinAlgebra.Term (Sig S)} (h : denote S (.app g [a, b]) = some y) :
    ∃ hs : (decl S.symbols 4 id).isSome = true, ∃ a' b', denote S a = some a' ∧ denote S b = some b' ∧
      y = .ac (.inl ⟨id, hs⟩) a' b' := by
  obtain ⟨k, wid, ys, hc, hargs, happ⟩ := denote_app h
  rw [hg] at hc
  obtain ⟨hk, hw⟩ := Prod.mk.inj (Option.some.inj hc)
  rw [← hk, ← hw] at happ
  obtain ⟨a', ys, rfl, ha, hargs⟩ := denoteArgs_cons hargs
  obtain ⟨b', ys, rfl, hb, hargs⟩ := denoteArgs_cons hargs
  rw [show denoteArgs S [] = some [] from rfl, Option.some.injEq] at hargs
  subst hargs
  by_cases hs : (decl S.symbols 4 id).isSome = true
  · refine ⟨hs, a', b', ha, hb, ?_⟩
    simp [SessionWire.app, SessionWire.symbol, hs, ACRepresentation.fold] at happ
    exact happ.symm
  · simp [SessionWire.app, SessionWire.symbol, hs] at happ

theorem denote_const_subst {S : TamarinAlgebra.Theory.Signature} {c : Symbol} {z : TamarinAlgebra.Term (Sig S)}
    (h : denote S (.app c []) = some z) (ρ : Variable → TamarinAlgebra.Term (Sig S)) : z.subst ρ = z := by
  obtain ⟨k, wid, ys, _, hargs, happ⟩ := denote_app h
  rw [show denoteArgs S [] = some [] from rfl, Option.some.injEq] at hargs
  subst hargs
  unfold SessionWire.app at happ
  by_cases k2 : (k == 2) = true
  · simp only [k2, ite_true, Option.bind_eq_bind] at happ
    cases hf : SessionWire.symbol (dictionary S).decls 2 wid with
    | none => simp [hf] at happ
    | some f =>
      simp only [hf, Option.bind_some] at happ
      split at happ
      · rename_i len
        simp only [Option.pure_def, Option.some.injEq] at happ
        subst happ
        show TamarinAlgebra.Term.free _ _ = _
        congr 1
        funext i
        exact absurd i.isLt (by simp [← len])
      · cases happ
  · by_cases k3 : (k == 3) = true
    · simp only [k2, k3, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind] at happ
      cases SessionWire.symbol (dictionary S).decls 3 wid <;> simp at happ
    · by_cases k4 : (k == 4) = true
      · simp only [k2, k3, k4, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind] at happ
        cases SessionWire.symbol (dictionary S).decls 4 wid <;> simp at happ
      · simp [k2, k3, k4] at happ

/-- A marked rule `g(a, g(b, c)) → g(r, c)` is redundant over a table that
holds the denotation of `g(a, b) → r`. -/
theorem plain_api {T : Theory} {E : Problem T.Sig} {g : Symbol} {id : UInt64} (hg : g.code T.signature = some (4, id))
    {a b c r : Term} {e rule : Equation T.Sig} (he : e ∈ E)
    (hel : T.denote (.app g [a, b]) = some e.lhs) (her : T.denote r = some e.rhs)
    (hl : T.denote (.app g [a, .app g [b, c]]) = some rule.lhs) (hr : T.denote (.app g [r, c]) = some rule.rhs) :
    Redundant E rule := by
  obtain ⟨el, er⟩ := e
  obtain ⟨rl, rr⟩ := rule
  obtain ⟨_, a₁, bc, ha₁, hbc, rfl⟩ := denote_ac hg hl
  obtain ⟨_, b₁, c₁, hb₁, hc₁, rfl⟩ := denote_ac hg hbc
  obtain ⟨_, a₂, b₂, ha₂, hb₂, rfl⟩ := denote_ac hg hel
  obtain ⟨_, r₃, c₃, hr₃, hc₃, rfl⟩ := denote_ac hg hr
  simp only [Theory.denote] at *
  rw [ha₁] at ha₂
  rw [hb₁] at hb₂
  rw [hc₁] at hc₃
  rw [her] at hr₃
  cases ha₂; cases hb₂; cases hc₃; cases hr₃
  exact plain_extension he

/-- A marked rule `g(a, g(i, w)) → w` is redundant over a table that holds
the denotations of `g(a, i) → o`, with `o` a constant, and `g(v, o) → v`. -/
theorem unit_api {T : Theory} {E : Problem T.Sig} {g o : Symbol} {id : UInt64} (hg : g.code T.signature = some (4, id))
    {a i : Term} {v w : Nat} {e₁ e₂ rule : Equation T.Sig} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (h₁l : T.denote (.app g [a, i]) = some e₁.lhs) (h₁r : T.denote (.app o []) = some e₁.rhs)
    (h₂l : T.denote (.app g [.var v .msg, .app o []]) = some e₂.lhs) (h₂r : T.denote (.var v .msg) = some e₂.rhs)
    (hl : T.denote (.app g [a, .app g [i, .var w .msg]]) = some rule.lhs)
    (hr : T.denote (.var w .msg) = some rule.rhs) :
    Redundant E rule := by
  obtain ⟨l₁, r₁⟩ := e₁
  obtain ⟨l₂, r₂⟩ := e₂
  obtain ⟨rl, rr⟩ := rule
  obtain ⟨_, a₁, iw, ha₁, hiw, rfl⟩ := denote_ac hg hl
  obtain ⟨_, i₁, w₁, hi₁, hw₁, rfl⟩ := denote_ac hg hiw
  obtain ⟨_, a₂, i₂, ha₂, hi₂, rfl⟩ := denote_ac hg h₁l
  obtain ⟨_, v₃, o₃, hv₃, ho₃, rfl⟩ := denote_ac hg h₂l
  have ground := denote_const_subst h₁r
  simp only [Theory.denote] at *
  rw [ha₁] at ha₂
  rw [hi₁] at hi₂
  rw [h₁r] at ho₃
  cases ha₂; cases hi₂; cases ho₃
  simp only [denote, Option.some.injEq] at hw₁ hv₃ hr h₂r
  subst hw₁ hv₃ hr h₂r
  exact unit_extension (v := ⟨v, .msg⟩) (w := ⟨w, .msg⟩) rfl ground he₁ he₂

/-- The unmarked builtin rules of the theory denote rules of `E`. -/
def Covers (T : Theory) (E : Problem T.Sig) : Prop :=
  ∀ l r, (l, r, false) ∈ T.builtinRules → ∃ e ∈ E, T.denote l = some e.lhs ∧ T.denote r = some e.rhs

theorem marked_redundant {T : Theory} {E : Problem T.Sig} (cov : Covers T E) {l r : Term}
    (hm : (l, r, true) ∈ T.builtinRules) {e : Equation T.Sig} (hl : T.denote l = some e.lhs)
    (hr : T.denote r = some e.rhs) : Redundant E e := by
  unfold Covers Theory.builtinRules at cov
  unfold Theory.builtinRules at hm
  simp only [List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · cases hdh : T.signature.dh
    · simp [hdh] at hm
    · simp only [hdh, ite_true] at hm cov
      have mem : ∀ {x}, x ∈ Builtin.dh → x ∈ (Builtin.dh ++ (if T.signature.xor then Builtin.xorRules else []) ++
          (if T.signature.bp then Builtin.bp else [])) :=
        fun h => List.mem_append_left _ (List.mem_append_left _ h)
      simp only [Builtin.dh, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false,
        and_false, false_or, and_true] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨e₁, he₁, h₁l, h₁r⟩ := cov _ _ (mem (by simp [Builtin.dh]) : (Builtin.mult Builtin.x1 (Builtin.inv Builtin.x1), Builtin.one, false) ∈ _)
        obtain ⟨e₂, he₂, h₂l, h₂r⟩ := cov _ _ (mem (by simp [Builtin.dh]) : (Builtin.mult Builtin.x1 Builtin.one, Builtin.x1, false) ∈ _)
        exact unit_api (g := .mult) (o := .one) (v := 1) (w := 2) rfl he₁ he₂ h₁l h₁r h₂l h₂r hl hr
      · obtain ⟨e₁, he₁, h₁l, h₁r⟩ := cov _ _ (mem (by simp [Builtin.dh]) :
          (Builtin.mult (Builtin.inv (Builtin.mult Builtin.x1 Builtin.x2)) Builtin.x2, Builtin.inv Builtin.x1, false) ∈ _)
        exact plain_api (g := .mult) rfl he₁ h₁l h₁r hl hr
      · obtain ⟨e₁, he₁, h₁l, h₁r⟩ := cov _ _ (mem (by simp [Builtin.dh]) :
          (Builtin.mult (Builtin.inv Builtin.x1) (Builtin.inv Builtin.x2), Builtin.inv (Builtin.mult Builtin.x1 Builtin.x2), false) ∈ _)
        exact plain_api (g := .mult) rfl he₁ h₁l h₁r hl hr
  · cases hxor : T.signature.xor
    · simp [hxor] at hm
    · simp only [hxor, ite_true] at hm cov
      have mem : ∀ {x}, x ∈ Builtin.xorRules → x ∈ ((if T.signature.dh then Builtin.dh else []) ++ Builtin.xorRules ++
          (if T.signature.bp then Builtin.bp else [])) :=
        fun h => List.mem_append_left _ (List.mem_append_right _ h)
      simp only [Builtin.xorRules, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false,
        and_false, false_or, and_true] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨e₁, he₁, h₁l, h₁r⟩ := cov _ _ (mem (by simp [Builtin.xorRules]) : (Builtin.xor Builtin.x1 Builtin.x1, Builtin.zero, false) ∈ _)
      obtain ⟨e₂, he₂, h₂l, h₂r⟩ := cov _ _ (mem (by simp [Builtin.xorRules]) : (Builtin.xor Builtin.x1 Builtin.zero, Builtin.x1, false) ∈ _)
      exact unit_api (g := .xor) (o := .zero) (v := 1) (w := 2) rfl he₁ he₂ h₁l h₁r h₂l h₂r hl hr
  · cases hbp : T.signature.bp
    · simp [hbp] at hm
    · simp [hbp, Builtin.bp] at hm

/-! ## The stated equations -/

theorem problem_cons {T : Theory} {l r : Term} {rest : List (Term × Term)} {P : Problem T.Sig}
    (h : T.problem ((l, r) :: rest) = some P) :
    ∃ e es, P = e :: es ∧ T.denote l = some e.lhs ∧ T.denote r = some e.rhs ∧ T.problem rest = some es := by
  unfold Theory.problem at h ⊢
  rw [List.mapM_cons] at h
  revert h
  generalize List.mapM (m := Option) _ rest = o
  intro h
  cases hl : T.denote l <;> cases hr : T.denote r <;> cases o <;> simp [hl, hr] at h
  exact ⟨_, _, h.symm, rfl, rfl, rfl⟩

theorem problem_cons_some {T : Theory} {l r : Term} {rest : List (Term × Term)} {e : Equation T.Sig}
    {es : Problem T.Sig} (hl : T.denote l = some e.lhs) (hr : T.denote r = some e.rhs)
    (hs : T.problem rest = some es) : T.problem ((l, r) :: rest) = some (e :: es) := by
  unfold Theory.problem at hs ⊢
  rw [List.mapM_cons, hs]
  simp [hl, hr]

/-- The denotations of the unmarked rules of a list are a part of the
denotations of the list that holds the denotation of every unmarked rule;
every other member is the denotation of a marked rule. -/
theorem filter_cover (T : Theory) :
    ∀ (L : List (Term × Term × Bool)) (RB : Problem T.Sig), T.problem (L.map fun x => (x.1, x.2.1)) = some RB →
      ∃ RBf, T.problem ((L.filter fun x => !x.2.2).map fun x => (x.1, x.2.1)) = some RBf ∧
        (∀ e ∈ RBf, e ∈ RB) ∧
        (∀ x ∈ L, x.2.2 = false → ∃ e ∈ RBf, T.denote x.1 = some e.lhs ∧ T.denote x.2.1 = some e.rhs) ∧
        ∀ e ∈ RB, e ∈ RBf ∨ ∃ x ∈ L, x.2.2 = true ∧ T.denote x.1 = some e.lhs ∧ T.denote x.2.1 = some e.rhs
  | [], RB, h => by
    simp only [List.map_nil, Theory.problem, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | (l, r, m) :: L, RB, h => by
    obtain ⟨e, es, rfl, hl, hr, hs⟩ := problem_cons h
    obtain ⟨RBf, hf, sub, cov, rest⟩ := filter_cover T L es hs
    cases m with
    | false =>
      refine ⟨e :: RBf, ?_, ?_, ?_, ?_⟩
      · simpa using problem_cons_some hl hr hf
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub x hx)
      · intro x hx hm
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, hl, hr⟩
        · obtain ⟨e', he', h'⟩ := cov x hx hm
          exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl List.mem_cons_self
        · rcases rest x hx with h | ⟨y, hy, h⟩
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
    | true =>
      refine ⟨RBf, by simpa using hf, fun x hx => List.mem_cons_of_mem _ (sub x hx), ?_, ?_⟩
      · intro x hx hm
        rcases List.mem_cons.mp hx with rfl | hx
        · cases hm
        · exact cov x hx hm
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr ⟨_, List.mem_cons_self, rfl, hl, hr⟩
        · rcases rest x hx with h | ⟨y, hy, h⟩
          · exact .inl h
          · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- The stated equations of a theory with rules denote a part `E` of its
rules, and every table between `E` and the rules has the reductions and normal
forms of the rules. -/
theorem equations_stated {T : Theory} {R : Problem T.Sig} (h : T.equations = some R) :
    ∃ E, T.problem T.statedRules = some E ∧ (∀ e ∈ E, e ∈ R) ∧
      ∀ E' : Problem T.Sig, (∀ e ∈ E, e ∈ E') → (∀ e ∈ E', e ∈ R) →
        (∀ a b, Reduces (ruleRoot E') a b ↔ Reduces (ruleRoot R) a b) ∧
        (∀ t, Normal (ruleRoot E') t ↔ Normal (ruleRoot R) t) := by
  rw [equations_builtinRules_of] at h
  have nf : (T.rules.all fun e => !e.1.hasName && !e.2.hasName) = true := by
    cases hn : T.rules.all fun e => !e.1.hasName && !e.2.hasName
    · simp [hn, guard, failure] at h
    · rfl
  simp only [nf, guard, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some, problem_append] at h
  cases hb : T.problem (T.builtinRules.map fun r => (r.1, r.2.1)) with
  | none => simp [hb] at h
  | some RB =>
  cases hu : T.problem T.rules with
  | none => simp [hb, hu] at h
  | some RU =>
  simp only [hb, hu, Option.bind_some, Option.some.injEq] at h
  subst h
  obtain ⟨RBf, hf, sub, cov, rest⟩ := filter_cover T _ RB hb
  have hE : T.problem T.statedRules = some (RBf ++ RU) := by
    unfold Theory.statedRules
    simp [problem_append, hf, hu]
  have subE : ∀ e ∈ RBf ++ RU, e ∈ RB ++ RU := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ (sub e he)
    · exact List.mem_append_right _ he
  have covers : Covers T (RBf ++ RU) := fun l r hm => by
    obtain ⟨e, he, h⟩ := cov _ hm rfl
    exact ⟨e, List.mem_append_left _ he, h⟩
  have red : ∀ r ∈ RB ++ RU, r ∈ RBf ++ RU ∨ Redundant (RBf ++ RU) r := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases rest r hr with h | ⟨x, hx, hm, hl, hr⟩
      · exact .inl (List.mem_append_left _ h)
      · obtain ⟨l, r', m⟩ := x
        simp only at hm
        subst hm
        exact .inr (marked_redundant covers hx hl hr)
    · exact .inl (List.mem_append_right _ hr)
  refine ⟨RBf ++ RU, hE, subE, fun E' sub₁ sub₂ => ?_⟩
  have red' : ∀ r ∈ RB ++ RU, r ∈ E' ∨ Redundant E' r := fun r hr =>
    (red r hr).imp (sub₁ r) (redundant_mono sub₁)
  obtain ⟨hred, hnorm⟩ := redundant_rules_of sub₂ red'
  exact ⟨fun a b => (hred a b).symm, fun t => (hnorm t).symm⟩

/-- What `certify_sound`, `reduce_correct` and `variants_correct` say of the
rules of a theory holds of its stated equations, and of every table between
them and the rules. -/
theorem equations_stated_canonical_of {T : Theory} {R : Problem T.Sig} (h : T.equations = some R) :
    ∃ E, T.problem T.statedRules = some E ∧ (∀ e ∈ E, e ∈ R) ∧
      ∀ E' : Problem T.Sig, (∀ e ∈ E, e ∈ E') → (∀ e ∈ E', e ∈ R) →
        (ReferenceReduction.Bound R → ReferenceReduction.Bound E') ∧
        (MaudeOperations.CanonicalPresentation (ruleRoot R) → MaudeOperations.CanonicalPresentation (ruleRoot E')) ∧
        (MaudeOperations.FiniteVariantProperty (ruleRoot E') ↔ MaudeOperations.FiniteVariantProperty (ruleRoot R)) ∧
        (∀ t u, MaudeOperations.ReductionReply (ruleRoot E') t u ↔ MaudeOperations.ReductionReply (ruleRoot R) t u) ∧
        (∀ q avoid rows, MaudeOperations.VariantReply (ruleRoot E') q avoid rows ↔
          MaudeOperations.VariantReply (ruleRoot R) q avoid rows) := by
  obtain ⟨E, hE, sub, same⟩ := equations_stated h
  refine ⟨E, hE, sub, fun E' sub₁ sub₂ => ?_⟩
  obtain ⟨hR, hN⟩ := same E' sub₁ sub₂
  obtain ⟨reply, fvp, variant⟩ := replies_congr hR hN
  exact ⟨fun b r hr => b r (sub₂ r hr), canonical_of_sub (ruleRoot_mono sub₂) hR, fvp, reply, variant⟩

/-! ## Rule lists that agree with the rules of a theory -/

theorem problem_mem {T : Theory} : ∀ {xs : List (Term × Term)} {P : Problem T.Sig}, T.problem xs = some P →
    (∀ x ∈ xs, ∃ e ∈ P, T.denote x.1 = some e.lhs ∧ T.denote x.2 = some e.rhs) ∧
      ∀ e ∈ P, ∃ x ∈ xs, T.denote x.1 = some e.lhs ∧ T.denote x.2 = some e.rhs
  | [], P, h => by
    simp only [Theory.problem, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | (l, r) :: xs, P, h => by
    obtain ⟨e, es, rfl, hl, hr, hs⟩ := problem_cons h
    obtain ⟨ih₁, ih₂⟩ := problem_mem hs
    refine ⟨fun x hx => ?_, fun e' he' => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨e, List.mem_cons_self, hl, hr⟩
      · obtain ⟨e', he', h'⟩ := ih₁ x hx
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨(l, r), List.mem_cons_self, hl, hr⟩
      · obtain ⟨x, hx, h'⟩ := ih₂ e' he'
        exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

theorem problem_of_denotes {T : Theory} : ∀ {xs : List (Term × Term)},
    (∀ x ∈ xs, ∃ a b, T.denote x.1 = some a ∧ T.denote x.2 = some b) → ∃ P, T.problem xs = some P
  | [], _ => ⟨[], rfl⟩
  | (l, r) :: xs, h => by
    obtain ⟨a, b, ha, hb⟩ := h (l, r) List.mem_cons_self
    obtain ⟨P, hP⟩ := problem_of_denotes fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨⟨a, b⟩ :: P, problem_cons_some (e := ⟨a, b⟩) ha hb hP⟩

section Agree
variable {T : Theory}
  (mc : ∀ {eqs : List (Term × Term)} {bindable : List Variable} {answers : List Subst},
    matchTerms T eqs bindable = .answer answers →
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ Matching.Complete p (· ∈ bindable) σs)
include mc

/-- An instance found by `Theory.instanceOf` is one modulo B, given what
`Api.matchTerms_correct` says of the matcher. -/
theorem instanceOf_sound_of {r p : Term × Term} (h : T.instanceOf r p = true) :
    ∃ rl rr pl pr, T.denote r.1 = some rl ∧ T.denote r.2 = some rr ∧ T.denote p.1 = some pl ∧
      T.denote p.2 = some pr ∧ InstanceModB (⟨pl, pr⟩ : Equation T.Sig) ⟨rl, rr⟩ := by
  unfold Theory.instanceOf at h
  replace h := ((Bool.and_eq_true _ _).mp h).2
  cases hm : matchTerms T [(r.1, p.1), (r.2, p.2)] (Term.varsArgs [r.1, r.2]) with
  | gaveUp | malformed => simp [hm] at h
  | answer answers =>
    cases answers with
    | nil => simp [hm] at h
    | cons a rest =>
      obtain ⟨P, σs, hP, al, c⟩ := mc hm
      obtain ⟨e₁, es, rfl, h₁l, h₁r, hs⟩ := problem_cons hP
      obtain ⟨e₂, es', rfl, h₂l, h₂r, -⟩ := problem_cons hs
      cases σs with
      | nil => exact al.elim
      | cons σ _ =>
        have m := (c.sound σ List.mem_cons_self).1
        exact ⟨_, _, _, _, h₁l, h₂l, h₁r, h₂r, σ, m e₁ List.mem_cons_self, m e₂ (by simp)⟩

theorem instanceOf_denotes {r p : Term × Term} (h : T.instanceOf r p = true) {e q : Equation T.Sig}
    (hrl : T.denote r.1 = some e.lhs) (hrr : T.denote r.2 = some e.rhs)
    (hpl : T.denote p.1 = some q.lhs) (hpr : T.denote p.2 = some q.rhs) : InstanceModB q e := by
  obtain ⟨rl, rr, pl, pr, h₁, h₂, h₃, h₄, i⟩ := instanceOf_sound_of mc h
  rw [h₁, Option.some.injEq] at hrl
  rw [h₂, Option.some.injEq] at hrr
  rw [h₃, Option.some.injEq] at hpl
  rw [h₄, Option.some.injEq] at hpr
  obtain ⟨el, er⟩ := e
  obtain ⟨ql, qr⟩ := q
  simp only at hrl hrr hpl hpr
  subst hrl hrr hpl hpr
  exact i

/-- A list of rules that agrees with the rules of a theory (`Theory.rulesAgree`)
denotes a table with their reductions, normal forms and replies. -/
theorem rulesAgree_canonical_of {L : List (Term × Term)} {R : Problem T.Sig}
    (h : T.equations = some R) (agree : T.rulesAgree L = true) :
    ∃ P, T.problem L = some P ∧
      (∀ a b, Reduces (ruleRoot P) a b ↔ Reduces (ruleRoot R) a b) ∧
      (∀ t, Normal (ruleRoot P) t ↔ Normal (ruleRoot R) t) ∧
      (ReferenceReduction.Bound R → ReferenceReduction.Bound P) ∧
      (MaudeOperations.CanonicalPresentation (ruleRoot R) → MaudeOperations.CanonicalPresentation (ruleRoot P)) ∧
      (MaudeOperations.FiniteVariantProperty (ruleRoot P) ↔ MaudeOperations.FiniteVariantProperty (ruleRoot R)) ∧
      (∀ t u, MaudeOperations.ReductionReply (ruleRoot P) t u ↔ MaudeOperations.ReductionReply (ruleRoot R) t u) ∧
      (∀ q avoid rows, MaudeOperations.VariantReply (ruleRoot P) q avoid rows ↔
        MaudeOperations.VariantReply (ruleRoot R) q avoid rows) := by
  simp only [Theory.rulesAgree, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at agree
  obtain ⟨inst, cover⟩ := agree
  have hR : T.problem ((T.builtinRules.map fun r => (r.1, r.2.1)) ++ T.rules) = some R := by
    have h' := h
    rw [equations_builtinRules_of] at h'
    cases hn : T.rules.all fun e => !e.1.hasName && !e.2.hasName
    · simp [hn, guard, failure] at h'
    · simpa [hn, guard] using h'
  obtain ⟨P, hP⟩ : ∃ P, T.problem L = some P := problem_of_denotes fun x hx => by
    obtain ⟨_, -, hi⟩ := inst x hx
    obtain ⟨_, _, pl, pr, -, -, h₁, h₂, -⟩ := instanceOf_sound_of mc hi
    exact ⟨pl, pr, h₁, h₂⟩
  obtain ⟨E, hE, subE, same⟩ := equations_stated h
  obtain ⟨hRE, hNE⟩ := same E (fun _ h => h) subE
  have sub : ∀ p ∈ P, ∃ r ∈ R, InstanceModB p r := by
    intro p hp
    obtain ⟨x, hx, hxl, hxr⟩ := (problem_mem hP).2 p hp
    obtain ⟨r, hr, hi⟩ := inst x hx
    obtain ⟨e, he, hel, her⟩ := (problem_mem hR).1 r hr
    exact ⟨e, he, instanceOf_denotes mc hi hel her hxl hxr⟩
  have cov : ∀ e ∈ E, ∃ p ∈ P, InstanceModB e p := by
    intro e he
    obtain ⟨x, hx, hxl, hxr⟩ := (problem_mem hE).2 e he
    obtain ⟨y, hy, hi⟩ := cover x hx
    obtain ⟨p, hp, hpl, hpr⟩ := (problem_mem hP).1 y hy
    exact ⟨p, hp, instanceOf_denotes mc hi hpl hpr hxl hxr⟩
  obtain ⟨toR, hRed, hNorm⟩ :=
    agree_of_roots (ruleRoot_of_instances sub) (ruleRoot_of_instances cov) hRE hNE
  obtain ⟨reply, fvp, variant⟩ := replies_congr hRed hNorm
  exact ⟨P, hP, hRed, hNorm, bound_of_instances sub, canonical_of_stepModulo toR hRed, fvp, reply, variant⟩

end Agree

end TamarinAlgebra.Api
