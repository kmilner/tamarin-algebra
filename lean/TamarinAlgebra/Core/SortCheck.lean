import TamarinAlgebra.Core.Algebra
import TamarinAlgebra.Spec.Algebra

namespace TamarinAlgebra

namespace Term
variable {sig : Signature}

theorem rootSort_equiv {t u : Term sig} (h : EquivB t u) : t.rootSort = u.rootSort := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | _ => rfl

theorem checkSort_widen (t : Term sig) {a b : SortId}
    (h : t.checkSort a = true) (hab : Subsort a b) : t.checkSort b = true := by
  have step (s : SortId) (h : Subsort.check s a = true) :
      Subsort.check s b = true :=
    (Subsort.check_iff s b).mpr (((Subsort.check_iff s a).mp h).trans hab)
  cases t <;> simp only [checkSort, Bool.and_eq_true] at *
  · exact step _ h
  · exact step _ h
  · exact ⟨step _ h.1, h.2⟩
  · exact ⟨⟨step _ h.1.1, h.1.2⟩, h.2⟩
  · exact ⟨⟨step _ h.1.1, h.1.2⟩, h.2⟩

theorem checkSort_complete {t : Term sig} {s : SortId} (h : HasSort t s) :
    t.checkSort s = true := by
  induction h with
  | var v => exact (Subsort.check_iff _ _).mpr (.refl _)
  | atom a => exact (Subsort.check_iff _ _).mpr (.refl _)
  | free f args h ih =>
    simp only [checkSort, Bool.and_eq_true, List.all_eq_true]
    exact ⟨(Subsort.check_iff _ _).mpr (.refl _), fun i _ => ih i⟩
  | comm f a b ha hb ia ib =>
    simp only [checkSort, Bool.and_eq_true]
    exact ⟨⟨(Subsort.check_iff _ _).mpr (.refl _), ia⟩, ib⟩
  | ac f a b ha hb ia ib =>
    simp only [checkSort, Bool.and_eq_true]
    exact ⟨⟨(Subsort.check_iff _ _).mpr (.refl _), ia⟩, ib⟩
  | widen h hab ih => exact checkSort_widen _ ih hab

theorem checkSort_iff (t : Term sig) (s : SortId) :
    t.checkSort s = true ↔ HasSort t s :=
  ⟨checkSort_sound t s, checkSort_complete⟩

end Term
end TamarinAlgebra
