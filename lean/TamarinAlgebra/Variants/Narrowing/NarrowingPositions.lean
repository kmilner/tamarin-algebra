import TamarinAlgebra.Rewrite.ContextualReduction
import TamarinAlgebra.Variants.StableVariants

/-! Positions at which a symbolic narrowing search must look after an
assignment. Reassociation can put a redex across the two source operands.
A step inside one exposed factor still belongs to its original operand,
even when a variable supplied an entire product. -/
namespace TamarinAlgebra.Rewriting.NarrowingPositions
open ConstructorVariants ACSubproductReduction ContextualReduction
variable {s : Signature} {R : Root s}

/-- Split out one chosen occurrence, retaining every other occurrence,
including duplicates equivalent to the selected factor. -/
private theorem expose [DecidableEq s.ACSym] (f : s.ACSym) {a p : Term s}
    (mem : p ∈ ACRepresentation.flatten f a) : ∃ k, EquivB a (plug f k p) := by
  have sub : DHProduct.Subbag f p a := by
    have haveClass : Cancellation.classOf p ∈ Cancellation.flatten f a := by
      rw [DHProduct.classes]
      exact List.mem_map_of_mem mem
    classical
    exact ⟨_,by rw [DHProduct.atom_factors f a p mem]; exact List.perm_cons_erase haveClass⟩
  rcases sub.context with eq|⟨k,eq⟩
  · exact ⟨none,eq⟩
  · exact ⟨some k,eq⟩

private theorem plug_left (f : s.ACSym) (k : Option (Term s)) (other : Term s) :
    ∃ rest, ∀ t : Term s, EquivB (.ac f (plug f k t) other) (plug f rest t) := by
  cases k with
  | none => exact ⟨some other,fun _ => .refl _⟩
  | some r => exact ⟨some (.ac f r other),fun t => .ac_assoc f t r other⟩

private theorem step_left [DecidableEq s.ACSym] (f : s.ACSym) (a b p q : Term s)
    (mem : p ∈ ACRepresentation.flatten f a) (st : StepModulo R p q) (k : Option (Term s))
    (original : EquivB (.ac f a b) (plug f k p)) :
    ∃ v, StepModulo R a v ∧ EquivB (.ac f v b) (plug f k q) := by
  obtain ⟨j,selected⟩ := expose f mem
  obtain ⟨rest,shape⟩ := plug_left f j b
  have before := (EquivB.ac_congr f selected (.refl b)).trans (shape p)
  refine ⟨plug f j q,?_,(shape q).trans (same_context f before original (.refl p) q)⟩
  exact (all_steps_iff f a _).mpr (.inr ⟨p,mem,q,j,st,selected,.refl _⟩)

/-- Every specialized step of a binary source product either selects a
top-level subbag or acts within one of its original operands. The target
keeps the same complement, including when a rewritten operand becomes
another product. Overlap between these alternatives is harmless. -/
theorem ac_children_iff [DecidableEq s.ACSym] (f : s.ACSym) (a b u : Term s) :
    StepModulo R (.ac f a b) u ↔ Occurrence R f (.ac f a b) u ∨
      (∃ v, StepModulo R a v ∧ EquivB (.ac f v b) u) ∨
      (∃ v, StepModulo R b v ∧ EquivB (.ac f a v) u) := by
  constructor
  · intro step
    rcases (all_steps_iff f _ _).mp step with root|⟨p,mem,q,k,st,original,after⟩
    · exact .inl root
    · rcases List.mem_append.mp (by simpa [ACRepresentation.flatten] using mem) with left|right
      · obtain ⟨v,hv,e⟩ := step_left f a b p q left st k original
        exact .inr (.inl ⟨v,hv,e.trans after⟩)
      · obtain ⟨v,hv,e⟩ := step_left f b a p q right st k ((EquivB.ac_swap f b a).trans original)
        exact .inr (.inr ⟨v,hv,(EquivB.ac_swap f a v).trans (e.trans after)⟩)
  · rintro (root|⟨_,⟨p,q,pre,st,post⟩,e⟩|⟨_,⟨p,q,pre,st,post⟩,e⟩)
    · exact (all_steps_iff f _ _).mpr (.inl root)
    · exact ⟨_,_,.ac_congr f pre (.refl b),.ac_left f b st,(EquivB.ac_congr f post (.refl b)).trans e⟩
    · exact ⟨_,_,.ac_congr f (.refl a) pre,.ac_right f a st,(EquivB.ac_congr f (.refl a) post).trans e⟩

end TamarinAlgebra.Rewriting.NarrowingPositions
