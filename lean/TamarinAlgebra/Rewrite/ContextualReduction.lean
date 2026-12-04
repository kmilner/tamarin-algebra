import TamarinAlgebra.AC.System.ACSubproductReduction

/-! Ordinary reduction by an arbitrary live rule table. Complete directional
matches at the outer head and one-step transitions inside its operands suffice
to build every edge. The search may evaluate them in any order. -/
namespace TamarinAlgebra.Rewriting.ContextualReduction
open ConstructorVariants ACSubproductReduction
variable {s : Signature} {R : Root s}

/-- One rule fires at the whole term, modulo structural equations. -/
def AtRoot (R : Root s) (a b : Term s) : Prop :=
  ∃ p q, EquivB a p ∧ R p q ∧ EquivB q b

theorem free_iff (f : s.FreeSym) (xs : Fin (s.arity f) → Term s) (b : Term s) :
    StepModulo R (.free f xs) b ↔ AtRoot R (.free f xs) b ∨
      ∃ i v, StepModulo R (xs i) v ∧ EquivB (.free f (fun j => if j = i then v else xs j)) b := by
  rw [free_steps_iff]
  apply or_congr_left
  constructor
  · rintro ⟨ys,v,h,hit,r⟩
    exact ⟨_,_,.free _ _ _ h,hit,r⟩
  · rintro ⟨p,q,l,hit,r⟩
    obtain ⟨ys,rfl,h⟩ := free_equiv_view l
    exact ⟨ys,q,h,hit,r⟩

private theorem left (f : s.CSym) (other : Term s) {a b : Term s} (st : StepModulo R a b) :
    StepModulo R (.comm f a other) (.comm f b other) := by
  obtain ⟨p,q,l,hit,r⟩ := st
  exact ⟨_,_,.comm_congr f l (.refl _),.comm_left f other hit,.comm_congr f r (.refl _)⟩

private theorem rebase {a b a' b' : Term s} (l : EquivB a' a) (st : StepModulo R a b) (r : EquivB b b') :
    StepModulo R a' b' := by
  obtain ⟨p,q,before,hit,after⟩ := st
  exact ⟨_,_,l.trans before,hit,after.trans r⟩

/-- In either orientation a step strictly under a C head changes exactly one
of the original operands. This preserves competition between parent and child
rewrites, including in a theory with several normal forms. -/
theorem comm_iff (f : s.CSym) (x y b : Term s) :
    StepModulo R (.comm f x y) b ↔ AtRoot R (.comm f x y) b ∨
      (∃ v, StepModulo R x v ∧ EquivB (.comm f v y) b) ∨
      (∃ v, StepModulo R y v ∧ EquivB (.comm f x v) b) := by
  constructor
  · rintro ⟨term,c,before,st,after⟩
    obtain ⟨a,d,rfl⟩ : ∃ a d, term = Term.comm f a d := by
      cases term with
      | comm g a d => obtain rfl : f = g := Head.comm.inj before.head_eq; exact ⟨a,d,rfl⟩
      | _ => cases before.head_eq
    cases st with
    | root hit => exact .inl ⟨_,_,before,hit,after⟩
    | comm_left _ _ child =>
      rcases (Commutative.equiv_iff ..).mp before with ⟨l,r⟩|⟨l,r⟩
      · exact .inr (.inl ⟨_,⟨_,_,l,child,.refl _⟩,(EquivB.comm_congr f (.refl _) r).trans after⟩)
      · exact .inr (.inr ⟨_,⟨_,_,r,child,.refl _⟩,(EquivB.comm_swap ..).trans
          ((EquivB.comm_congr f (.refl _) l).trans after)⟩)
    | comm_right _ _ child =>
      rcases (Commutative.equiv_iff ..).mp before with ⟨l,r⟩|⟨l,r⟩
      · exact .inr (.inr ⟨_,⟨_,_,r,child,.refl _⟩,(EquivB.comm_congr f l (.refl _)).trans after⟩)
      · exact .inr (.inl ⟨_,⟨_,_,l,child,.refl _⟩,(EquivB.comm_swap ..).trans
          ((EquivB.comm_congr f r (.refl _)).trans after)⟩)
  · rintro (⟨_,_,l,hit,r⟩|⟨v,hit,r⟩|⟨v,hit,r⟩)
    · exact ⟨_,_,l,.root hit,r⟩
    · exact rebase (.refl _) (left f y hit) r
    · exact rebase (.comm_swap ..) (left f x hit) ((EquivB.comm_swap ..).trans r)

end TamarinAlgebra.Rewriting.ContextualReduction
