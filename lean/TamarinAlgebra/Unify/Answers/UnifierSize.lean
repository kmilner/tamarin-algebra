import TamarinAlgebra.Core.ACRepresentation
import TamarinAlgebra.Core.FiniteOccurs
import TamarinAlgebra.Core.VariablePermutation

/-! Finite terms grow by the size of each substituted image minus the one
variable node it replaces. This gives a refutation before AC allocation,
including when several variables occur on both sides under different heads. -/
namespace TamarinAlgebra.UnifierSize
open FiniteOccurs
variable {sig : Signature}

theorem sum_parts {n : Nat} (a b : Fin n → Nat) :
    (List.ofFn fun i => a i + b i).sum = (List.ofFn a).sum + (List.ofFn b).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    omega

theorem sum_flat (ls : List (List Nat)) : ls.flatten.sum = (ls.map List.sum).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [List.sum_append,ih]

private theorem sum_perm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

theorem weighted_le (weight : Variable → Nat) (xs ys : List Variable)
    (le : ∀ v, xs.count v ≤ ys.count v) : (xs.map weight).sum ≤ (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have pos := le x
    simp only [List.count_cons_self] at pos
    have perm := List.perm_cons_erase (a := x) (l := ys) (List.count_pos_iff.mp (by omega))
    have smaller : ∀ v, xs.count v ≤ (ys.erase x).count v := by
      intro v
      have eq := perm.count_eq v
      have h := le v
      simp only [List.count_cons] at h eq
      omega
    have sum := sum_perm (perm.map weight)
    have tail := ih _ smaller
    simp only [List.map_cons,List.sum_cons] at *
    omega

end TamarinAlgebra.UnifierSize
