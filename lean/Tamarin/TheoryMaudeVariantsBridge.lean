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

end Tamarin.TheoryMaudeVariants
