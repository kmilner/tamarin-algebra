import Tamarin.TheoryMaudeVariants
import Tamarin.MaudeVariantsReach
import Tamarin.MaudeVariantsSemantics

/-!
# The signature of a table and the signature of the Maude variants generator

The terms of a variant check live over the dictionary of the table and all
ambient names (`TableAmbient.sig d`); the generator of Maude's `get variants`
works over numbered symbols (`MaudeVariants.Sig lay.syms`). `embT` writes a
term of the table as a term of the generator, as the generator's decoder reads
the same rows; `backT` reads a term of the generator back, a subterm whose top
symbol is not a symbol of the table (a fact wrapper) as one fixed name of its
sort. When the declarations of the dictionary and the layout agree (`Agree`) and
the equations of the generator are the rules of the table (`RulesMatch`), the
two maps form a `MaudeVariantsReach.Bridge` (`bridge`).
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport Rewriting TotalUnifyWire

section Maps
variable (d : Dictionary) (lay : Layout)

/-- The atom of the generator for a name of the table side: a table name and
an ambient name below `2^64` that no table name shadows as the decoder reads
them, the other ambient names at spare arguments from `2^65` on. -/
def embAtom : (TableAmbient.sig d).Atom → Nat
  | .inl a => 8 * a.val.1.toNat + codeOfSort a.val.2
  | .inr (n, s) =>
    8 * (if n < UInt64.size then (if (n.toUInt64, s) ∈ d.atoms then 2 * UInt64.size + 2 * n + 1 else n)
      else 2 * n) + codeOfSort s

/-- The name of the table side of an atom of the generator: the decoder's
reading for an argument below `2^64`, the spare names of `embAtom` above. -/
def backAtom (a : Nat) : (TableAmbient.sig d).Atom :=
  if a / 8 < UInt64.size then SessionWire.name d (a / 8).toUInt64 (MaudeVariants.atomSort a)
  else if a / 8 % 2 = 0 then .inr (a / 8 / 2, MaudeVariants.atomSort a)
  else .inr ((a / 8 - 2 * UInt64.size - 1) / 2, MaudeVariants.atomSort a)

/-- The symbol of the dictionary of kind `k` with the id `f`. -/
def backSym (k : UInt64) (f : Nat) : Option (Symbol d.decls k) :=
  if h : f < UInt64.size ∧ (decl d.decls k f.toUInt64).isSome then some ⟨f.toUInt64, h.2⟩ else none

/-- The free symbol of the dictionary with the id `f` and its arity in the generator. -/
def backFree (f : Nat) : Option {g : Symbol d.decls 2 // (Sig lay.syms).arity f = d.sig.arity g} :=
  match backSym d 2 f with
  | some g => if h : (Sig lay.syms).arity f = d.sig.arity g then some ⟨g, h⟩ else none
  | none => none

/-- The name a subterm of the generator with a foreign top symbol of sort `S` reads back as. -/
def junk (S : SortId) : Term (TableAmbient.sig d) := .atom (.inr (0, S))

/-- A term of the table side as a term of the generator. -/
def embT : Term (TableAmbient.sig d) → Term (MaudeVariants.Sig lay.syms)
  | .var v => .var v
  | .atom a => .atom (embAtom d a)
  | .free (.inl f) args =>
    if h : (Sig lay.syms).arity f.val.toNat = d.sig.arity f then
      .free f.val.toNat fun i => embT (args (Fin.cast h i))
    else .atom 0
  | .free (.inr f) _ => f.elim
  | .comm (.inl f) a b => .comm f.val.toNat (embT a) (embT b)
  | .comm (.inr f) _ _ => f.elim
  | .ac (.inl f) a b => .ac f.val.toNat (embT a) (embT b)
  | .ac (.inr f) _ _ => f.elim

/-- A term of the generator read back on the table side. -/
def backT : Term (MaudeVariants.Sig lay.syms) → Term (TableAmbient.sig d)
  | .var v => .var v
  | .atom a => .atom (backAtom d a)
  | .free f args =>
    match backFree d lay f with
    | some g => .free (.inl g.val) fun i => backT (args (Fin.cast g.property.symm i))
    | none => junk d ((Sig lay.syms).outputSort f)
  | .comm f a b =>
    match backSym d 3 f with
    | some g => .comm (.inl g) (backT a) (backT b)
    | none => junk d ((Sig lay.syms).cSort f)
  | .ac f a b =>
    match backSym d 4 f with
    | some g => .ac (.inl g) (backT a) (backT b)
    | none => junk d ((Sig lay.syms).acSort f)

/-- Every symbol of the term is a symbol of the dictionary, which `backT` keeps. -/
def Tidy : Term (MaudeVariants.Sig lay.syms) → Prop
  | .var _ | .atom _ => True
  | .free f args => (backFree d lay f).isSome ∧ ∀ i, Tidy (args i)
  | .comm f a b => (backSym d 3 f).isSome ∧ Tidy a ∧ Tidy b
  | .ac f a b => (backSym d 4 f).isSome ∧ Tidy a ∧ Tidy b

end Maps

section Atoms
variable {d : Dictionary}

theorem codeOfSort_lt (s : SortId) : codeOfSort s < 8 := by cases s <;> decide

theorem sortOfCode_codeOfSort (s : SortId) : (sortOfCode (codeOfSort s)).getD .msg = s := by cases s <;> rfl

theorem codeOfSort_sortOfCode {c : Nat} (h : c ≤ 4) : codeOfSort ((sortOfCode c).getD .msg) = c := by
  match c, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem atomSort_atomOf (k : Nat) (s : SortId) : MaudeVariants.atomSort (8 * k + codeOfSort s) = s := by
  have := codeOfSort_lt s
  have h : (8 * k + codeOfSort s) % 8 = codeOfSort s := by omega
  simp only [MaudeVariants.atomSort, h, sortOfCode_codeOfSort]

theorem atomOf_div (k : Nat) (s : SortId) : (8 * k + codeOfSort s) / 8 = k := by
  have := codeOfSort_lt s
  omega

theorem embAtom_sort {lay : Layout} (a : (TableAmbient.sig d).Atom) :
    (Sig lay.syms).atomSort (embAtom d a) = (TableAmbient.sig d).atomSort a := by
  rcases a with ⟨⟨id, s⟩, h⟩ | ⟨n, s⟩
  · exact atomSort_atomOf _ _
  · exact atomSort_atomOf _ _

theorem backAtom_sort {lay : Layout} (a : Nat) :
    (TableAmbient.sig d).atomSort (backAtom d a) = (Sig lay.syms).atomSort a := by
  unfold backAtom SessionWire.name
  split
  · split <;> rfl
  · split <;> rfl

theorem backAtom_embAtom (a : (TableAmbient.sig d).Atom) : backAtom d (embAtom d a) = a := by
  rcases a with ⟨⟨id, s⟩, h⟩ | ⟨n, s⟩
  · have hid := id.toNat_lt_size
    simp only [embAtom, backAtom, atomOf_div, atomSort_atomOf, ite_eq_left hid, Nat.toUInt64_eq,
      UInt64.ofNat_toNat, SessionWire.name, dite_eq_left h]
  · simp only [embAtom, backAtom, atomOf_div, atomSort_atomOf]
    by_cases hn : n < UInt64.size
    · by_cases hm : (n.toUInt64, s) ∈ d.atoms
      · have h1 : ¬ 2 * UInt64.size + 2 * n + 1 < UInt64.size := by omega
        have h2 : ¬ (2 * UInt64.size + 2 * n + 1) % 2 = 0 := by omega
        have h3 : (2 * UInt64.size + 2 * n + 1 - 2 * UInt64.size - 1) / 2 = n := by omega
        simp only [ite_eq_left hn, ite_eq_left hm, ite_eq_right h1, ite_eq_right h2, h3]
      · simp only [ite_eq_left hn, ite_eq_right hm, SessionWire.name, Nat.toUInt64_eq] at hm ⊢
        rw [dite_eq_right hm, UInt64.toNat_ofNat_of_lt' hn]
    · have h1 : ¬ 2 * n < UInt64.size := by omega
      have h2 : 2 * n % 2 = 0 := by omega
      have h3 : 2 * n / 2 = n := by omega
      simp only [ite_eq_right hn, ite_eq_right h1, ite_eq_left h2, h3]

theorem embAtom_injective {a b : (TableAmbient.sig d).Atom} (h : embAtom d a = embAtom d b) : a = b := by
  rw [← backAtom_embAtom a, h, backAtom_embAtom]

/-- The generator atom of a name as the decoder reads it. -/
theorem embAtom_name {k : Nat} (hk : k < UInt64.size) (s : SortId) :
    embAtom d (SessionWire.name d k.toUInt64 s) = 8 * k + codeOfSort s := by
  unfold SessionWire.name
  split
  · next h => simp only [embAtom, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hk]
  · next h => simp only [embAtom, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hk, ite_eq_left hk] at h ⊢
              rw [ite_eq_right h]

end Atoms

section Symbols
variable {d : Dictionary} {lay : Layout}

theorem decl_info {k : UInt64} (g : Symbol d.decls k) : decl d.decls k g.val = some (info g) := by
  simp [info]

theorem backSym_val {k : UInt64} (g : Symbol d.decls k) : backSym d k g.val.toNat = some g := by
  have h : g.val.toNat < UInt64.size ∧ (decl d.decls k g.val.toNat.toUInt64).isSome := by
    simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact ⟨g.val.toNat_lt_size, g.property⟩
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat] at h
  simp only [backSym, Nat.toUInt64_eq, UInt64.ofNat_toNat, dite_eq_left h]

theorem backSym_some {k : UInt64} {f : Nat} {g : Symbol d.decls k} (h : backSym d k f = some g) :
    g.val.toNat = f := by
  unfold backSym at h
  split at h
  · next hf => cases h; simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hf.1]
  · cases h

theorem backFree_some {f : Nat} {g} (h : backFree d lay f = some g) : g.val.val.toNat = f := by
  unfold backFree at h
  split at h
  · next g' hg => split at h
                  · cases h; exact backSym_some hg
                  · cases h
  · cases h

theorem backFree_of_backSym {f : Nat} {g : Symbol d.decls 2} (hg : backSym d 2 f = some g)
    (ar : (Sig lay.syms).arity f = d.sig.arity g) : backFree d lay f = some ⟨g, ar⟩ := by
  simp only [backFree, hg, dite_eq_left ar]

theorem backT_free_some {f : Nat} {args} {g} (h : backFree d lay f = some g) :
    backT d lay (.free f args) = .free (.inl g.val) fun i => backT d lay (args (Fin.cast g.property.symm i)) := by
  simp only [backT, h]

theorem backT_free_none {f : Nat} {args} (h : backFree d lay f = none) :
    backT d lay (.free f args) = junk d ((Sig lay.syms).outputSort f) := by
  simp only [backT, h]

theorem backT_comm_some {f : Nat} {a b} {g} (h : backSym d 3 f = some g) :
    backT d lay (.comm f a b) = .comm (.inl g) (backT d lay a) (backT d lay b) := by
  simp only [backT, h]

theorem backT_comm_none {f : Nat} {a b} (h : backSym d 3 f = none) :
    backT d lay (.comm f a b) = junk d ((Sig lay.syms).cSort f) := by
  simp only [backT, h]

theorem backT_ac_some {f : Nat} {a b} {g} (h : backSym d 4 f = some g) :
    backT d lay (.ac f a b) = .ac (.inl g) (backT d lay a) (backT d lay b) := by
  simp only [backT, h]

theorem backT_ac_none {f : Nat} {a b} (h : backSym d 4 f = none) :
    backT d lay (.ac f a b) = junk d ((Sig lay.syms).acSort f) := by
  simp only [backT, h]

theorem embT_free {f : Symbol d.decls 2} {args} (h : (Sig lay.syms).arity f.val.toNat = d.sig.arity f) :
    embT d lay (.free (.inl f) args) = .free f.val.toNat fun i => embT d lay (args (Fin.cast h i)) := by
  simp only [embT, dite_eq_left h]

end Symbols

/-- The declarations of the dictionary and the layout agree: a symbol of the
dictionary is a symbol of the layout with the same id, arity and sorts, and
every symbol of the layout's theory (a free one below the wrappers) is declared
in the dictionary. -/
structure Agree (d : Dictionary) (lay : Layout) : Prop where
  free : ∀ id x, decl d.decls 2 id = some x →
    id.toNat < lay.wrap ∧ lay.freeOk.getD id.toNat false = true ∧
    (lay.syms.free.getD id.toNat (#[], .msg)).1.size = x.inputs.length ∧
    (∀ i : Fin x.inputs.length,
      ((lay.syms.free.getD id.toNat (#[], .msg)).1.getD i.val .msg).toSort = sortOf (x.inputs.get i)) ∧
    (lay.syms.free.getD id.toNat (#[], .msg)).2.toSort = sortOf x.output
  comm : ∀ id x, decl d.decls 3 id = some x →
    lay.commOk.getD id.toNat false = true ∧ (lay.syms.comm.getD id.toNat .msg).toSort = sortOf x.output
  ac : ∀ id x, decl d.decls 4 id = some x →
    lay.acOk.getD id.toNat false = true ∧ (lay.syms.ac.getD id.toNat .msg).toSort = sortOf x.output
  free_ok : ∀ f, f < lay.wrap → lay.freeOk.getD f false = true →
    f < UInt64.size ∧ (decl d.decls 2 f.toUInt64).isSome
  comm_ok : ∀ f, lay.commOk.getD f false = true → f < UInt64.size ∧ (decl d.decls 3 f.toUInt64).isSome
  ac_ok : ∀ f, lay.acOk.getD f false = true → f < UInt64.size ∧ (decl d.decls 4 f.toUInt64).isSome

/-- The equations of the generator are the rules of the table: each instance of
a rule is, through `embT`, an instance of an equation, and `backT` of each
sorted instance of an equation is an instance of a rule. -/
def RulesMatch (d : Dictionary) (lay : Layout) (rs : Problem d.sig)
    (th : MaudeVariants.Theory lay.syms) : Prop :=
  (∀ r ∈ TableAmbient.liftRules rs, ∀ σ : Substitution (TableAmbient.sig d), ∃ e ∈ th.eqs,
    ∃ κ : Nat → Term (MaudeVariants.Sig lay.syms), (∀ j, HasSort (κ j) (e.vs j)) ∧
      EquivB (Dag.eval κ e.lhs) (embT d lay (σ.apply r.lhs)) ∧
      EquivB (Dag.eval κ e.rhs) (embT d lay (σ.apply r.rhs))) ∧
  (∀ e ∈ th.eqs, ∀ κ : Nat → Term (MaudeVariants.Sig lay.syms), (∀ j, HasSort (κ j) (e.vs j)) →
    ∃ r ∈ TableAmbient.liftRules rs, ∃ θ : Substitution (TableAmbient.sig d),
      EquivB (backT d lay (Dag.eval κ e.lhs)) (θ.apply r.lhs) ∧
      EquivB (backT d lay (Dag.eval κ e.rhs)) (θ.apply r.rhs))

namespace Agree
variable {d : Dictionary} {lay : Layout} (ag : Agree d lay)
include ag

theorem arity (f : Symbol d.decls 2) : (Sig lay.syms).arity f.val.toNat = d.sig.arity f :=
  (ag.free f.val (info f) (decl_info f)).2.2.1

theorem inputSort (f : Symbol d.decls 2) (i : Fin ((Sig lay.syms).arity f.val.toNat)) :
    (Sig lay.syms).inputSort f.val.toNat i = d.sig.inputSort f (Fin.cast (ag.arity f) i) :=
  (ag.free f.val (info f) (decl_info f)).2.2.2.1 (Fin.cast (ag.arity f) i)

theorem outputSort (f : Symbol d.decls 2) : (Sig lay.syms).outputSort f.val.toNat = d.sig.outputSort f :=
  (ag.free f.val (info f) (decl_info f)).2.2.2.2

theorem cSort (f : Symbol d.decls 3) : (Sig lay.syms).cSort f.val.toNat = d.sig.cSort f :=
  (ag.comm f.val (info f) (decl_info f)).2

theorem acSort (f : Symbol d.decls 4) : (Sig lay.syms).acSort f.val.toNat = d.sig.acSort f :=
  (ag.ac f.val (info f) (decl_info f)).2

theorem backFree_val (f : Symbol d.decls 2) : backFree d lay f.val.toNat = some ⟨f, ag.arity f⟩ :=
  backFree_of_backSym (backSym_val f) _

end Agree

section Terms
variable {d : Dictionary} {lay : Layout}

theorem backT_embT (ag : Agree d lay) (a : Term (TableAmbient.sig d)) : backT d lay (embT d lay a) = a := by
  induction a with
  | var => rfl
  | atom a => exact congrArg Term.atom (backAtom_embAtom a)
  | free f args ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f), backT_free_some (ag.backFree_val f)]
      congr 1
      funext i
      exact ih _
    · exact f.elim
  | comm f a b ha hb =>
    rcases f with f | f
    · simp only [embT]
      rw [backT_comm_some (backSym_val f), ha, hb]
    · exact f.elim
  | ac f a b ha hb =>
    rcases f with f | f
    · simp only [embT]
      rw [backT_ac_some (backSym_val f), ha, hb]
    · exact f.elim

theorem embT_injective (ag : Agree d lay) {a b : Term (TableAmbient.sig d)} (h : embT d lay a = embT d lay b) :
    a = b := by
  rw [← backT_embT ag a, h, backT_embT ag]

theorem embT_occurs (ag : Agree d lay) (a : Term (TableAmbient.sig d)) (v : Variable) :
    (embT d lay a).Occurs v ↔ a.Occurs v := by
  induction a with
  | var => rfl
  | atom => exact Iff.rfl
  | free f args ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f)]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨_, (ih _).mp hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨Fin.cast (ag.arity f).symm i, (ih i).mpr hi⟩
    · exact f.elim
  | comm f a b ha hb | ac f a b ha hb =>
    rcases f with f | f
    · simp only [embT]
      exact or_congr ha hb
    · exact f.elim

theorem embT_subst (ag : Agree d lay) (σ : Variable → Term (TableAmbient.sig d)) (a : Term (TableAmbient.sig d)) :
    embT d lay (a.subst σ) = (embT d lay a).subst fun v => embT d lay (σ v) := by
  induction a with
  | var => rfl
  | atom => rfl
  | free f args ih =>
    rcases f with f | f
    · simp only [Term.subst, embT_free (ag.arity f), ih]
    · exact f.elim
  | comm f a b ha hb | ac f a b ha hb =>
    rcases f with f | f
    · simp only [Term.subst, embT, ha, hb]
    · exact f.elim

theorem backT_subst (σ : Variable → Term (Sig lay.syms)) (a : Term (Sig lay.syms)) :
    backT d lay (a.subst σ) = (backT d lay a).subst fun v => backT d lay (σ v) := by
  induction a with
  | var => rfl
  | atom => rfl
  | free f args ih =>
    cases hb : backFree d lay f with
    | none => simp only [Term.subst, backT_free_none hb, junk]
    | some g => simp only [Term.subst, backT_free_some hb, ih]
  | comm f a b ha hb =>
    cases hg : backSym d 3 f with
    | none => simp only [Term.subst, backT_comm_none hg, junk]
    | some g => simp only [Term.subst, backT_comm_some hg, ha, hb]
  | ac f a b ha hb =>
    cases hg : backSym d 4 f with
    | none => simp only [Term.subst, backT_ac_none hg, junk]
    | some g => simp only [Term.subst, backT_ac_some hg, ha, hb]

theorem embT_sort (ag : Agree d lay) {a : Term (TableAmbient.sig d)} {k : SortId} (h : HasSort a k) :
    HasSort (embT d lay a) k := by
  induction h with
  | var v => exact .var v
  | atom a =>
    have := HasSort.atom (sig := Sig lay.syms) (embAtom d a)
    rw [embAtom_sort] at this
    exact this
  | free f args _ ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f)]
      have := HasSort.free (sig := Sig lay.syms) f.val.toNat (fun i => embT d lay (args (Fin.cast (ag.arity f) i)))
        (fun i => by rw [ag.inputSort]; exact ih _)
      rw [ag.outputSort] at this
      exact this
    · exact f.elim
  | comm f a b _ _ ha hb =>
    rcases f with f | f
    · have := HasSort.comm (sig := Sig lay.syms) f.val.toNat _ _ (by rw [ag.cSort]; exact ha)
        (by rw [ag.cSort]; exact hb)
      rw [ag.cSort] at this
      exact this
    · exact f.elim
  | ac f a b _ _ ha hb =>
    rcases f with f | f
    · have := HasSort.ac (sig := Sig lay.syms) f.val.toNat _ _ (by rw [ag.acSort]; exact ha)
        (by rw [ag.acSort]; exact hb)
      rw [ag.acSort] at this
      exact this
    · exact f.elim
  | widen _ h ih => exact .widen ih h

theorem backT_sort (ag : Agree d lay) {a : Term (Sig lay.syms)} {k : SortId} (h : HasSort a k) :
    HasSort (backT d lay a) k := by
  induction h with
  | var v => exact .var v
  | atom a =>
    have := HasSort.atom (sig := TableAmbient.sig d) (backAtom d a)
    rw [backAtom_sort (lay := lay)] at this
    exact this
  | free f args _ ih =>
    cases hb : backFree d lay f with
    | none => rw [backT_free_none hb]; exact HasSort.atom (sig := TableAmbient.sig d) (Sum.inr (0, _))
    | some g =>
      obtain ⟨g, ar⟩ := g
      have hf : g.val.toNat = f := backFree_some hb
      subst hf
      rw [backT_free_some hb]
      have := HasSort.free (sig := TableAmbient.sig d) (.inl g)
        (fun i => backT d lay (args (Fin.cast ar.symm i)))
        (fun i => by have := ih (Fin.cast ar.symm i); rw [ag.inputSort] at this; exact this)
      rw [ag.outputSort]
      exact this
  | comm f a b _ _ ha hb =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg]; exact HasSort.atom (sig := TableAmbient.sig d) (Sum.inr (0, _))
    | some g =>
      have hf : g.val.toNat = f := backSym_some hg
      subst hf
      rw [backT_comm_some hg]
      rw [ag.cSort] at ha hb ⊢
      exact HasSort.comm (sig := TableAmbient.sig d) (.inl g) _ _ ha hb
  | ac f a b _ _ ha hb =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg]; exact HasSort.atom (sig := TableAmbient.sig d) (Sum.inr (0, _))
    | some g =>
      have hf : g.val.toNat = f := backSym_some hg
      subst hf
      rw [backT_ac_some hg]
      rw [ag.acSort] at ha hb ⊢
      exact HasSort.ac (sig := TableAmbient.sig d) (.inl g) _ _ ha hb
  | widen _ h ih => exact .widen ih h

theorem embT_equiv (ag : Agree d lay) {a b : Term (TableAmbient.sig d)} (h : EquivB a b) :
    EquivB (embT d lay a) (embT d lay b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | free f a b _ ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f), embT_free (ag.arity f)]
      exact .free _ _ _ fun i => ih _
    · exact f.elim
  | comm_congr f _ _ ih ik =>
    rcases f with f | f
    · simp only [embT]; exact .comm_congr _ ih ik
    · exact f.elim
  | ac_congr f _ _ ih ik =>
    rcases f with f | f
    · simp only [embT]; exact .ac_congr _ ih ik
    · exact f.elim
  | comm_swap f =>
    rcases f with f | f
    · simp only [embT]; exact .comm_swap _ _ _
    · exact f.elim
  | ac_swap f =>
    rcases f with f | f
    · simp only [embT]; exact .ac_swap _ _ _
    · exact f.elim
  | ac_assoc f =>
    rcases f with f | f
    · simp only [embT]; exact .ac_assoc _ _ _ _
    · exact f.elim

theorem backT_equiv {a b : Term (Sig lay.syms)} (h : EquivB a b) :
    EquivB (backT d lay a) (backT d lay b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | free f a b _ ih =>
    cases hb : backFree d lay f with
    | none => rw [backT_free_none hb, backT_free_none hb]; exact .refl _
    | some g => rw [backT_free_some hb, backT_free_some hb]; exact .free _ _ _ fun i => ih _
  | comm_congr f _ _ ih ik =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg, backT_comm_none hg]; exact .refl _
    | some g => rw [backT_comm_some hg, backT_comm_some hg]; exact .comm_congr _ ih ik
  | ac_congr f _ _ ih ik =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .refl _
    | some g => rw [backT_ac_some hg, backT_ac_some hg]; exact .ac_congr _ ih ik
  | comm_swap f =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg, backT_comm_none hg]; exact .refl _
    | some g => rw [backT_comm_some hg, backT_comm_some hg]; exact .comm_swap _ _ _
  | ac_swap f =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .refl _
    | some g => rw [backT_ac_some hg, backT_ac_some hg]; exact .ac_swap _ _ _
  | ac_assoc f =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .refl _
    | some g => simp only [backT_ac_some hg]; exact .ac_assoc _ _ _ _

theorem tidy_embT (ag : Agree d lay) (a : Term (TableAmbient.sig d)) : Tidy d lay (embT d lay a) := by
  induction a with
  | var => trivial
  | atom => trivial
  | free f args ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f)]
      simp only [Tidy]
      exact ⟨by rw [ag.backFree_val f]; rfl, fun i => ih _⟩
    · exact f.elim
  | comm f a b ha hb =>
    rcases f with f | f
    · simp only [embT, Tidy]
      exact ⟨by rw [backSym_val f]; rfl, ha, hb⟩
    · exact f.elim
  | ac f a b ha hb =>
    rcases f with f | f
    · simp only [embT, Tidy]
      exact ⟨by rw [backSym_val f]; rfl, ha, hb⟩
    · exact f.elim

theorem tidy_equiv {a b : Term (Sig lay.syms)} (h : EquivB a b) : Tidy d lay a ↔ Tidy d lay b := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | free f a b _ ih =>
    simp only [Tidy]
    exact and_congr_right fun _ => forall_congr' ih
  | comm_congr f _ _ ih ik | ac_congr f _ _ ih ik =>
    simp only [Tidy]
    rw [ih, ik]
  | comm_swap f a b | ac_swap f a b =>
    simp only [Tidy]
    exact and_congr_right fun _ => And.comm
  | ac_assoc f a b c =>
    simp only [Tidy]
    constructor
    · rintro ⟨h, ⟨_, ha, hb⟩, hc⟩
      exact ⟨h, ha, h, hb, hc⟩
    · rintro ⟨h, ha, _, hb, hc⟩
      exact ⟨h, ⟨h, ha, hb⟩, hc⟩

end Terms

section Steps
variable {s : Signature} {R : Root s}

private theorem stepModulo_equiv {a a' b b' : Term s} (ha : EquivB a a') (h : StepModulo R a' b')
    (hb : EquivB b' b) : StepModulo R a b := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact ⟨x, y, ha.trans hx, st, hy.trans hb⟩

private theorem stepModulo_free (f : s.FreeSym) (args args' : Fin (s.arity f) → Term s) (i : Fin (s.arity f))
    (h : StepModulo R (args i) (args' i)) (same : ∀ j, j ≠ i → args' j = args j) :
    StepModulo R (.free f args) (.free f args') := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  let a1 : Fin (s.arity f) → Term s := fun j => if j = i then x else args j
  have e1 : a1 i = x := by simp [a1]
  refine ⟨.free f a1, .free f fun j => if j = i then y else a1 j, ?_, Step.free f a1 i (by rw [e1]; exact st), ?_⟩
  · refine .free f _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [e1]
      exact hx
    · simp only [a1, ite_eq_right hj]
      exact .refl _
  · refine .free f _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      exact hy
    · simp only [a1, ite_eq_right hj]
      rw [same j hj]
      exact .refl _

private theorem stepModulo_comm_left (f : s.CSym) (c : Term s) {a b : Term s} (h : StepModulo R a b) :
    StepModulo R (.comm f a c) (.comm f b c) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact ⟨_, _, .comm_congr f hx (.refl c), .comm_left f c st, .comm_congr f hy (.refl c)⟩

private theorem stepModulo_comm_right (f : s.CSym) (c : Term s) {a b : Term s} (h : StepModulo R a b) :
    StepModulo R (.comm f c a) (.comm f c b) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact ⟨_, _, .comm_congr f (.refl c) hx, .comm_right f c st, .comm_congr f (.refl c) hy⟩

private theorem stepModulo_ac_left (f : s.ACSym) (c : Term s) {a b : Term s} (h : StepModulo R a b) :
    StepModulo R (.ac f a c) (.ac f b c) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact ⟨_, _, .ac_congr f hx (.refl c), .ac_left f c st, .ac_congr f hy (.refl c)⟩

private theorem stepModulo_ac_right (f : s.ACSym) (c : Term s) {a b : Term s} (h : StepModulo R a b) :
    StepModulo R (.ac f c a) (.ac f c b) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact ⟨_, _, .ac_congr f (.refl c) hx, .ac_right f c st, .ac_congr f (.refl c) hy⟩

end Steps

section Rewrite
variable {d : Dictionary} {lay : Layout} {rs : Problem d.sig} {th : MaudeVariants.Theory lay.syms}

private theorem embT_step_of_step (ag : Agree d lay) (rm : RulesMatch d lay rs th) (gd : th.Good)
    {a b : Term (TableAmbient.sig d)} (h : Step (ruleRoot (TableAmbient.liftRules rs)) a b) :
    StepModulo (ruleRoot th.rules) (embT d lay a) (embT d lay b) := by
  induction h with
  | root h =>
    obtain ⟨r, hr, σ, rfl, rfl⟩ := h
    obtain ⟨e, he, κ, hκ, h1, h2⟩ := rm.1 r hr σ
    exact ⟨_, _, h1.symm, .root (eqn_root he (gd.eqs e he) hκ), h2⟩
  | @free f args i u _ ih =>
    rcases f with f | f
    · rw [embT_free (ag.arity f), embT_free (ag.arity f)]
      have at_i : ∀ k, k = i → StepModulo (ruleRoot th.rules) (embT d lay (args k))
          (embT d lay (if k = i then u else args k)) := by
        intro k hk; subst hk; rw [ite_eq_left rfl]; exact ih
      have off_i : ∀ k, k ≠ i → embT d lay (if k = i then u else args k) = embT d lay (args k) := by
        intro k hk; rw [ite_eq_right hk]
      refine stepModulo_free _ _ _ (Fin.cast (ag.arity f).symm i) (at_i _ (Fin.ext rfl)) ?_
      intro j hj
      refine off_i _ fun e => hj (Fin.ext ?_)
      have := congrArg Fin.val e
      exact this
    · exact f.elim
  | comm_left f c _ ih =>
    rcases f with f | f
    · simp only [embT]; exact stepModulo_comm_left _ _ ih
    · exact f.elim
  | comm_right f c _ ih =>
    rcases f with f | f
    · simp only [embT]; exact stepModulo_comm_right _ _ ih
    · exact f.elim
  | ac_left f c _ ih =>
    rcases f with f | f
    · simp only [embT]; exact stepModulo_ac_left _ _ ih
    · exact f.elim
  | ac_right f c _ ih =>
    rcases f with f | f
    · simp only [embT]; exact stepModulo_ac_right _ _ ih
    · exact f.elim

/-- A rewrite step of the table, through `embT`, is a step of the generator. -/
theorem embT_step (ag : Agree d lay) (rm : RulesMatch d lay rs th) (gd : th.Good)
    {a b : Term (TableAmbient.sig d)} (h : StepModulo (ruleRoot (TableAmbient.liftRules rs)) a b) :
    StepModulo (ruleRoot th.rules) (embT d lay a) (embT d lay b) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  exact stepModulo_equiv (embT_equiv ag hx) (embT_step_of_step ag rm gd st) (embT_equiv ag hy)

/-- A root step of the generator read back is a step of the table. -/
theorem backT_root (rm : RulesMatch d lay rs th) (gd : th.Good) {a b : Term (Sig lay.syms)}
    (h : ruleRoot th.rules a b) :
    StepModulo (ruleRoot (TableAmbient.liftRules rs)) (backT d lay a) (backT d lay b) := by
  obtain ⟨r, hr, σ, rfl, rfl⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  have he' : e ∈ th.eqs := Array.mem_toList_iff.mp he
  have ge := gd.eqs e he'
  let κ : Nat → Term (Sig lay.syms) := fun j => σ.image ⟨j, e.vs j⟩
  have hl : σ.apply e.rule.lhs = Dag.eval κ e.lhs := Dag.eval_subst _ _ _ ge.lhs
  have hr' : σ.apply e.rule.rhs = Dag.eval κ e.rhs := Dag.eval_subst _ _ _ ge.rhs
  obtain ⟨r', hr'', θ, h1, h2⟩ := rm.2 e he' κ (fun j => σ.sorted _)
  rw [hl, hr']
  exact ⟨_, _, h1, .root ⟨r', hr'', θ, rfl, rfl⟩, h2.symm⟩

private theorem backT_step_of_tidy (rm : RulesMatch d lay rs th) (gd : th.Good) {a b : Term (Sig lay.syms)}
    (h : Step (ruleRoot th.rules) a b) :
    Tidy d lay a → StepModulo (ruleRoot (TableAmbient.liftRules rs)) (backT d lay a) (backT d lay b) := by
  induction h with
  | root h => intro _; exact backT_root rm gd h
  | @free f args i u _ ih =>
    intro ht
    simp only [Tidy] at ht
    obtain ⟨hs, hargs⟩ := ht
    obtain ⟨⟨g, ar⟩, hb⟩ := Option.isSome_iff_exists.mp hs
    rw [backT_free_some hb, backT_free_some hb]
    have at_i : ∀ k, k = i → StepModulo (ruleRoot (TableAmbient.liftRules rs)) (backT d lay (args k))
        (backT d lay (if k = i then u else args k)) := by
      intro k hk; subst hk; rw [ite_eq_left rfl]; exact ih (hargs k)
    have off_i : ∀ k, k ≠ i → backT d lay (if k = i then u else args k) = backT d lay (args k) := by
      intro k hk; rw [ite_eq_right hk]
    refine stepModulo_free _ _ _ (Fin.cast ar i) (at_i _ (Fin.ext rfl)) ?_
    intro j hj
    refine off_i _ fun e => hj (Fin.ext ?_)
    have := congrArg Fin.val e
    exact this
  | comm_left f c _ ih =>
    intro ht
    simp only [Tidy] at ht
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    rw [backT_comm_some hg, backT_comm_some hg]
    exact stepModulo_comm_left _ _ (ih ht.2.1)
  | comm_right f c _ ih =>
    intro ht
    simp only [Tidy] at ht
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    rw [backT_comm_some hg, backT_comm_some hg]
    exact stepModulo_comm_right _ _ (ih ht.2.2)
  | ac_left f c _ ih =>
    intro ht
    simp only [Tidy] at ht
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    rw [backT_ac_some hg, backT_ac_some hg]
    exact stepModulo_ac_left _ _ (ih ht.2.1)
  | ac_right f c _ ih =>
    intro ht
    simp only [Tidy] at ht
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    rw [backT_ac_some hg, backT_ac_some hg]
    exact stepModulo_ac_right _ _ (ih ht.2.2)

/-- A step of the generator from the image of a term of the table comes back as
a step of the table: the image has no foreign symbol, so the step is not inside one. -/
theorem embT_step_back (ag : Agree d lay) (rm : RulesMatch d lay rs th) (gd : th.Good)
    {a : Term (TableAmbient.sig d)} {u : Term (Sig lay.syms)}
    (h : StepModulo (ruleRoot th.rules) (embT d lay a) u) :
    StepModulo (ruleRoot (TableAmbient.liftRules rs)) a (backT d lay u) := by
  obtain ⟨x, y, hx, st, hy⟩ := h
  have ht : Tidy d lay x := (tidy_equiv hx).mp (tidy_embT ag a)
  have := stepModulo_equiv (backT_equiv hx) (backT_step_of_tidy rm gd st ht) (backT_equiv hy)
  rwa [backT_embT ag] at this

private theorem backT_reduces_of_step (rm : RulesMatch d lay rs th) (gd : th.Good) {a b : Term (Sig lay.syms)}
    (h : Step (ruleRoot th.rules) a b) :
    Reduces (ruleRoot (TableAmbient.liftRules rs)) (backT d lay a) (backT d lay b) := by
  induction h with
  | root h => exact .step (backT_root rm gd h)
  | free f args i _ ih =>
    cases hb : backFree d lay f with
    | none => rw [backT_free_none hb, backT_free_none hb]; exact .basis (.refl _)
    | some g =>
      rw [backT_free_some hb, backT_free_some hb]
      refine .free _ _ _ fun j => ?_
      by_cases hj : Fin.cast g.property.symm j = i
      · subst hj
        rw [ite_eq_left rfl]
        exact ih
      · rw [ite_eq_right hj]
        exact .basis (.refl _)
  | comm_left f c _ ih =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg, backT_comm_none hg]; exact .basis (.refl _)
    | some g => rw [backT_comm_some hg, backT_comm_some hg]; exact .comm _ ih (.basis (.refl _))
  | comm_right f c _ ih =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg, backT_comm_none hg]; exact .basis (.refl _)
    | some g => rw [backT_comm_some hg, backT_comm_some hg]; exact .comm _ (.basis (.refl _)) ih
  | ac_left f c _ ih =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .basis (.refl _)
    | some g => rw [backT_ac_some hg, backT_ac_some hg]; exact .ac _ ih (.basis (.refl _))
  | ac_right f c _ ih =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .basis (.refl _)
    | some g => rw [backT_ac_some hg, backT_ac_some hg]; exact .ac _ (.basis (.refl _)) ih

/-- `backT` carries reductions of the generator to reductions of the table; a
step inside a foreign symbol becomes an identity. -/
theorem backT_reduces (rm : RulesMatch d lay rs th) (gd : th.Good) {a b : Term (Sig lay.syms)}
    (h : Reduces (ruleRoot th.rules) a b) :
    Reduces (ruleRoot (TableAmbient.liftRules rs)) (backT d lay a) (backT d lay b) := by
  induction h with
  | basis h => exact .basis (backT_equiv h)
  | step h =>
    obtain ⟨x, y, hx, st, hy⟩ := h
    exact .trans (.basis (backT_equiv hx)) (.trans (backT_reduces_of_step rm gd st) (.basis (backT_equiv hy)))
  | trans _ _ ih ik => exact .trans ih ik
  | free f a b _ ih =>
    cases hb : backFree d lay f with
    | none => rw [backT_free_none hb, backT_free_none hb]; exact .basis (.refl _)
    | some g => rw [backT_free_some hb, backT_free_some hb]; exact .free _ _ _ fun j => ih _
  | comm f _ _ ih ik =>
    cases hg : backSym d 3 f with
    | none => rw [backT_comm_none hg, backT_comm_none hg]; exact .basis (.refl _)
    | some g => rw [backT_comm_some hg, backT_comm_some hg]; exact .comm _ ih ik
  | ac f _ _ ih ik =>
    cases hg : backSym d 4 f with
    | none => rw [backT_ac_none hg, backT_ac_none hg]; exact .basis (.refl _)
    | some g => rw [backT_ac_some hg, backT_ac_some hg]; exact .ac _ ih ik

/-- The bridge between the table and the generator. -/
def bridge (ag : Agree d lay) (rm : RulesMatch d lay rs th) (g : th.Good) :
    MaudeVariantsReach.Bridge (ruleRoot (TableAmbient.liftRules rs)) (ruleRoot th.rules) where
  emb := embT d lay
  back := backT d lay
  back_emb := backT_embT ag
  emb_var _ := rfl
  back_var _ := rfl
  emb_occurs := embT_occurs ag
  emb_subst := embT_subst ag
  back_subst := backT_subst
  emb_sort := embT_sort ag
  back_sort := backT_sort ag
  emb_equiv := embT_equiv ag
  back_equiv := backT_equiv
  emb_step := embT_step ag rm g
  emb_step_back := embT_step_back ag rm g
  back_reduces := backT_reduces rm g

theorem bridge_emb (ag : Agree d lay) (rm : RulesMatch d lay rs th) (g : th.Good) :
    (bridge ag rm g).emb = embT d lay := rfl

theorem bridge_back (ag : Agree d lay) (rm : RulesMatch d lay rs th) (g : th.Good) :
    (bridge ag rm g).back = backT d lay := rfl

end Rewrite

section Clean

/-- Every name of the term has a wire sort code and an argument below `2^64`. -/
def Named {y : Syms} : Term (Sig y) → Prop
  | .var _ => True
  | .atom a => a % 8 ≤ 4 ∧ a / 8 < UInt64.size
  | .free _ args => ∀ i, Named (args i)
  | .comm _ a b | .ac _ a b => Named a ∧ Named b

variable {d : Dictionary} {lay : Layout}

/-- `embT` undoes `backT` on a term whose symbols are symbols of the dictionary
and whose names are read by the decoder. -/
theorem embT_backT (ag : Agree d lay) (t : Term (Sig lay.syms)) (ht : Tidy d lay t) (hn : Named t) :
    embT d lay (backT d lay t) = t := by
  induction t with
  | var => rfl
  | atom a =>
    obtain ⟨h1, h2⟩ := hn
    show Term.atom (embAtom d (backAtom d a)) = .atom a
    unfold backAtom
    rw [ite_eq_left h2, embAtom_name h2, MaudeVariants.atomSort, codeOfSort_sortOfCode h1]
    congr 1
    exact Nat.div_add_mod (a : Nat) 8
  | free f args ih =>
    simp only [Tidy] at ht
    simp only [Named] at hn
    obtain ⟨⟨g, ar⟩, hb⟩ := Option.isSome_iff_exists.mp ht.1
    have hf : g.val.toNat = f := backFree_some hb
    subst hf
    rw [backT_free_some hb, embT_free (ag.arity g)]
    congr 1
    funext i
    exact ih _ (ht.2 _) (hn _)
  | comm f a b ha hb =>
    simp only [Tidy] at ht
    simp only [Named] at hn
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    have hf : g.val.toNat = f := backSym_some hg
    subst hf
    rw [backT_comm_some hg]
    simp only [embT]
    rw [ha ht.2.1 hn.1, hb ht.2.2 hn.2]
  | ac f a b ha hb =>
    simp only [Tidy] at ht
    simp only [Named] at hn
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ht.1
    have hf : g.val.toNat = f := backSym_some hg
    subst hf
    rw [backT_ac_some hg]
    simp only [embT]
    rw [ha ht.2.1 hn.1, hb ht.2.2 hn.2]

private theorem getD_eval {s : Signature} {P : Term s → Prop} (ρ : Nat → Term s) (args : List (Dag s)) (i : Nat)
    (hd : P Dag.dflt) (h : ∀ x ∈ args, P (Dag.eval ρ x)) : P ((args.map (Dag.eval ρ)).getD i Dag.dflt) := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : (args.map (Dag.eval ρ))[i]? with
  | none => exact hd
  | some t =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
    exact h x hx

private theorem tidy_fold {f : Nat} (hs : (backSym d 4 f).isSome) :
    ∀ (t : Term (Sig lay.syms)) (ts : List (Term (Sig lay.syms))), (∀ x ∈ t :: ts, Tidy d lay x ∧ Named x) →
      Tidy d lay (ACRepresentation.fold f t ts) ∧ Named (ACRepresentation.fold f t ts)
  | t, [], h => h t List.mem_cons_self
  | t, u :: us, h => by
    have ht := h t List.mem_cons_self
    have hr := tidy_fold hs u us (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [ACRepresentation.fold, Tidy, Named]
    exact ⟨⟨hs, ht.1, hr.1⟩, ht.2, hr.2⟩

private theorem tidy_eval (ag : Agree d lay) {ρ : Nat → Term (Sig lay.syms)}
    (hρ : ∀ k, Tidy d lay (ρ k) ∧ Named (ρ k)) (x : D lay.syms) (hc : cleanD lay x = true) :
    Tidy d lay (Dag.eval ρ x) ∧ Named (Dag.eval ρ x) := by
  induction x using Dag.induct' with
  | var i => rw [Dag.eval_var]; exact hρ i
  | atom a =>
    rw [Dag.eval_atom]
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨trivial, hc⟩
  | free f args ih =>
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hw, hok⟩, _⟩, hall⟩ := hc
    obtain ⟨hlt, hdecl⟩ := ag.free_ok f hw hok
    have hs : backSym d 2 f = some ⟨f.toUInt64, hdecl⟩ := by
      simp only [backSym, dite_eq_left (show f < UInt64.size ∧ _ from ⟨hlt, hdecl⟩)]
    have ar : (Sig lay.syms).arity f = d.sig.arity (⟨f.toUInt64, hdecl⟩ : Symbol d.decls 2) := by
      have := ag.arity ⟨f.toUInt64, hdecl⟩
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hlt] at this
      exact this
    have each : ∀ y ∈ args, Tidy d lay (Dag.eval ρ y) ∧ Named (Dag.eval ρ y) := fun y hy =>
      ih y hy (List.all_eq_true.mp hall ⟨y, hy⟩ (List.mem_attach _ _))
    rw [Dag.eval_free]
    simp only [Tidy, Named]
    refine ⟨⟨by rw [backFree_of_backSym hs ar]; rfl, fun i => ?_⟩, fun i => ?_⟩
    · exact getD_eval (P := fun t => Tidy d lay t) ρ args i trivial fun y hy => (each y hy).1
    · exact getD_eval (P := fun t => Named t) ρ args i trivial fun y hy => (each y hy).2
  | comm f a b ha hb =>
    simp only [cleanD, Bool.and_eq_true] at hc
    obtain ⟨⟨hok, hca⟩, hcb⟩ := hc
    obtain ⟨hlt, hdecl⟩ := ag.comm_ok f hok
    have hs : (backSym d 3 f).isSome := by
      simp only [backSym, dite_eq_left (show f < UInt64.size ∧ _ from ⟨hlt, hdecl⟩)]; rfl
    rw [Dag.eval_comm]
    have ra := ha hca
    have rb := hb hcb
    simp only [Tidy, Named]
    exact ⟨⟨hs, ra.1, rb.1⟩, ra.2, rb.2⟩
  | ac f args ih =>
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hok, _⟩, hall⟩ := hc
    obtain ⟨hlt, hdecl⟩ := ag.ac_ok f hok
    have hs : (backSym d 4 f).isSome := by
      simp only [backSym, dite_eq_left (show f < UInt64.size ∧ _ from ⟨hlt, hdecl⟩)]; rfl
    have each : ∀ y ∈ args, Tidy d lay (Dag.eval ρ y) ∧ Named (Dag.eval ρ y) := fun y hy =>
      ih y hy (List.all_eq_true.mp hall ⟨y, hy⟩ (List.mem_attach _ _))
    rw [Dag.eval_ac]
    cases hm : args.map (Dag.eval ρ) with
    | nil => exact ⟨trivial, trivial⟩
    | cons t ts =>
      refine tidy_fold hs t ts fun z hz => ?_
      rw [← hm] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact each y hy

/-- On the values of clean dags at variables, `embT` undoes `backT`. -/
theorem embT_backT_eval (ag : Agree d lay) {ρ : Nat → Term (MaudeVariants.Sig lay.syms)}
    (hρ : ∀ k, ∃ v, ρ k = .var v) {x : MaudeVariants.D lay.syms} (hc : cleanD lay x = true) :
    embT d lay (backT d lay (Dag.eval ρ x)) = Dag.eval ρ x := by
  have h := tidy_eval (ρ := ρ) ag (fun k => by obtain ⟨v, hv⟩ := hρ k; rw [hv]; exact ⟨trivial, trivial⟩) x hc
  exact embT_backT ag _ h.1 h.2

end Clean

end Tamarin.TheoryMaudeVariants
