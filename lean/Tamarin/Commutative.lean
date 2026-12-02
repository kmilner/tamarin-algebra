import Tamarin.Cancellation
import Tamarin.GroundACEquality
import Tamarin.VariablePermutation
import Tamarin.ACRepresentation

/-! Unification at a binary commutative head modulo B. Each orientation
contributes two equations to the *same* residual conjunction. The operands
are unrestricted terms and the statement quantifies over sorted simultaneous
substitutions. Commutativity gives no reassociation or identity law. -/
namespace Tamarin.Commutative
open Cancellation
variable {sig : Signature}

private def children : Term sig → List (Class sig)
  | .comm _ a b => [classOf a, classOf b]
  | _ => []

private theorem children_perm {s t : Term sig} (h : EquivB s t) :
    (children s).Perm (children t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | comm_congr f ha hb _ _ =>
    simp only [children, Quotient.sound (s := termSetoid sig) ha,
      Quotient.sound (s := termSetoid sig) hb, classOf, List.Perm.refl]
  | comm_swap => exact .swap _ _ []
  | free | ac_swap | ac_assoc | ac_congr => exact .refl _

private theorem pair_perm {α} {a b c d : α} (h : [a,b].Perm [c,d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm := h.mem_iff.mp (List.mem_cons_self ..)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Or.inl ⟨rfl, List.cons.inj (List.perm_singleton.mp h.cons_inv) |>.1⟩
  · have hp := h.trans (List.Perm.swap a c [])
    exact Or.inr ⟨rfl, List.cons.inj (List.perm_singleton.mp hp.cons_inv) |>.1⟩

theorem equiv_iff (f : sig.CSym) (a b c d : Term sig) :
    EquivB (.comm f a b) (.comm f c d) ↔
      (EquivB a c ∧ EquivB b d) ∨ (EquivB a d ∧ EquivB b c) := by
  constructor
  · intro h
    rcases pair_perm (children_perm h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨Quotient.exact ha, Quotient.exact hb⟩
    · exact Or.inr ⟨Quotient.exact ha, Quotient.exact hb⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact .comm_congr f ha hb
    · exact (EquivB.comm_congr f ha hb).trans (.comm_swap f d c)

end Tamarin.Commutative
