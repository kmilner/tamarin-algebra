import Std

/-!
# Terms, sorts and equality modulo the axioms

The syntax every other definition is about, and the axioms B of the operators.

* `SortId` and `Subsort`: the sorts of Tamarin's terms and their order (`pub`,
  `fresh` and `nat` below `msg`; `node` unrelated), without Maude's
  transport-only sort TOP.
* `Variable`: an identity and a sort. `Signature`: free operators with an arity
  and sorts, binary commutative (C) and associative-commutative (AC) operators
  with one sort each, and names (`Atom`), which no substitution instantiates.
* `Term`, with `Term.Occurs` and the simultaneous substitution `Term.subst`.
* `HasSort`: the sorts of a term. A term has the sort of its root and every
  sort above it; arguments must have the declared input sorts.
* `EquivB`: equality modulo B, the least congruence that makes every C operator
  commutative and every AC operator associative and commutative. There are no
  unit, idempotence, cancellation or exponent laws; the equations of a theory
  are rewrite rules (`Spec/Rewriting.lean`), not part of B. `EquivB` is
  defined on raw syntax; where sorts matter a statement asks for `HasSort`
  separately.

Also here, because later definitions use them: ground terms (`Term.Ground`),
the executable sort test `Term.checkSort` with the root sort `Term.rootSort`
(`checkSort_sound`: a passed test gives `HasSort`), the list of the variables
of a term (`Term.variables`), and `ACRepresentation.fold`, which reads a
nonempty list of terms as a product of one AC operator.

Binary trees are mathematical syntax: an AC product of `n` factors is any of
its bracketings, all equal modulo B. There is no empty product.
-/

namespace TamarinAlgebra

/-- The subsort order in `lterm.rs`, without Maude's transport-only TOP sort. -/
inductive SortId where
  | pub | fresh | msg | node | nat
  deriving DecidableEq, Repr

inductive Subsort : SortId → SortId → Prop where
  | refl (s) : Subsort s s
  | pub_msg : Subsort .pub .msg
  | fresh_msg : Subsort .fresh .msg
  | nat_msg : Subsort .nat .msg

theorem Subsort.trans {a b c : SortId} (h : Subsort a b) (k : Subsort b c) :
    Subsort a c := by
  cases h <;> cases k <;> constructor

/-- `id` is an injective encoding of Rust's full (name, sort, index) identity.
It is not just `LVar.idx`. Each sort has an unbounded supply of variables. -/
structure Variable where
  id : Nat
  sort : SortId
  deriving DecidableEq, Repr

/-- Symbol identities are abstract, separate namespaces. The adapter must
preserve all identity-bearing Rust attributes. Atoms are rigid names, including
skolem constants; they cannot be instantiated by a substitution.

C and AC operations are binary and homogeneous. Free symbols have fixed
arity and input/result sorts. This covers the declarations emitted by
`maude_print.rs`; equations attached to those declarations are not part of B.
No decidable equality or finite enumeration is needed to state the semantics. -/
structure Signature where
  FreeSym : Type
  CSym : Type
  ACSym : Type
  Atom : Type
  arity : FreeSym → Nat
  inputSort : (f : FreeSym) → Fin (arity f) → SortId
  outputSort : FreeSym → SortId
  cSort : CSym → SortId
  acSort : ACSym → SortId
  atomSort : Atom → SortId

inductive Term (sig : Signature) where
  | var : Variable → Term sig
  | atom : sig.Atom → Term sig
  | free : (f : sig.FreeSym) → (Fin (sig.arity f) → Term sig) → Term sig
  | comm : sig.CSym → Term sig → Term sig → Term sig
  | ac : sig.ACSym → Term sig → Term sig → Term sig

namespace Term
variable {sig : Signature}

/-- Occurrence is about variable identity, not printed names. -/
def Occurs (v : Variable) : Term sig → Prop
  | .var w => v = w
  | .atom _ => False
  | .free _ args => ∃ i, Occurs v (args i)
  | .comm _ a b | .ac _ a b => Occurs v a ∨ Occurs v b

/-- Simultaneous, one-step substitution. Images are not recursively chased.
Composition is stated explicitly in `Substitution.lean`. -/
def subst (σ : Variable → Term sig) : Term sig → Term sig
  | .var v => σ v
  | .atom a => .atom a
  | .free f args => .free f (fun i => subst σ (args i))
  | .comm f a b => .comm f (subst σ a) (subst σ b)
  | .ac f a b => .ac f (subst σ a) (subst σ b)

end Term

/-- A variable may be instantiated with a term of a narrower sort.
Node is incomparable with Msg, and Pub/Fresh/Nat are pairwise incomparable. -/
inductive HasSort {sig : Signature} : Term sig → SortId → Prop where
  | var (v) : HasSort (.var v) v.sort
  | atom (a) : HasSort (.atom a) (sig.atomSort a)
  | free (f args) (h : ∀ i, HasSort (args i) (sig.inputSort f i)) :
      HasSort (.free f args) (sig.outputSort f)
  | comm (f a b) (ha : HasSort a (sig.cSort f)) (hb : HasSort b (sig.cSort f)) :
      HasSort (.comm f a b) (sig.cSort f)
  | ac (f a b) (ha : HasSort a (sig.acSort f)) (hb : HasSort b (sig.acSort f)) :
      HasSort (.ac f a b) (sig.acSort f)
  | widen {t a b} : HasSort t a → Subsort a b → HasSort t b

theorem HasSort.subst {sig : Signature} {t : Term sig} {s : SortId}
    (h : HasSort t s) (σ : Variable → Term sig)
    (hσ : ∀ v, HasSort (σ v) v.sort) : HasSort (t.subst σ) s := by
  induction h with
  | var v => exact hσ v
  | atom a => exact .atom a
  | free f args _ ih => exact .free f _ ih
  | comm f a b _ _ ha hb => exact .comm f _ _ ha hb
  | ac f a b _ _ ha hb => exact .ac f _ _ ha hb
  | widen _ h ih => exact .widen ih h

/-- The least congruence generated by C and AC, called B-equivalence.
There is no constructor for arbitrary user equations or rewrite steps.
The relation is defined on raw syntax; solver inputs and substitutions must
also satisfy `HasSort`. This keeps typing obligations explicit. -/
inductive EquivB {sig : Signature} : Term sig → Term sig → Prop where
  | refl (t) : EquivB t t
  | symm {a b} : EquivB a b → EquivB b a
  | trans {a b c} : EquivB a b → EquivB b c → EquivB a c
  | free (f : sig.FreeSym) (a b : Fin (sig.arity f) → Term sig)
      (h : ∀ i, EquivB (a i) (b i)) : EquivB (.free f a) (.free f b)
  | comm_congr (f) {a b c d} : EquivB a c → EquivB b d →
      EquivB (.comm f a b) (.comm f c d)
  | ac_congr (f) {a b c d} : EquivB a c → EquivB b d →
      EquivB (.ac f a b) (.ac f c d)
  | comm_swap (f a b) : EquivB (.comm f a b) (.comm f b a)
  | ac_swap (f a b) : EquivB (.ac f a b) (.ac f b a)
  | ac_assoc (f a b c) : EquivB (.ac f (.ac f a b) c) (.ac f a (.ac f b c))

def Term.Ground {sig : Signature} (t : Term sig) : Prop :=
  ∀ v, ¬ t.Occurs v

/-- Executable subsort test, including the incomparable Node sort. -/
def Subsort.check : SortId → SortId → Bool
  | a, b => a == b || (b == .msg && (a == .pub || a == .fresh || a == .nat))

theorem Subsort.check_iff (a b : SortId) : check a b = true ↔ Subsort a b := by
  cases a <;> cases b <;> simp [check] <;>
    first | constructor | (intro h; cases h)

namespace Term
variable {sig : Signature}

/-- The declared result sort alone does not establish well-sortedness:
children must also be checked. -/
def rootSort : Term sig → SortId
  | .var v => v.sort
  | .atom a => sig.atomSort a
  | .free f _ => sig.outputSort f
  | .comm f _ _ => sig.cSort f
  | .ac f _ _ => sig.acSort f

theorem rootSort_le {t : Term sig} {s : SortId} (h : HasSort t s) : Subsort t.rootSort s := by
  induction h with
  | widen _ hab ih => exact ih.trans hab
  | _ => exact .refl _

def checkSort : Term sig → SortId → Bool
  | .var v, s => Subsort.check v.sort s
  | .atom a, s => Subsort.check (sig.atomSort a) s
  | .free f args, s => Subsort.check (sig.outputSort f) s &&
      (List.finRange (sig.arity f)).all (fun i => checkSort (args i) (sig.inputSort f i))
  | .comm f a b, s => Subsort.check (sig.cSort f) s &&
      checkSort a (sig.cSort f) && checkSort b (sig.cSort f)
  | .ac f a b, s => Subsort.check (sig.acSort f) s &&
      checkSort a (sig.acSort f) && checkSort b (sig.acSort f)

theorem checkSort_sound (t : Term sig) (s : SortId) (h : t.checkSort s = true) :
    HasSort t s := by
  induction t generalizing s with
  | var v => exact .widen (.var v) ((Subsort.check_iff _ _).mp h)
  | atom a => exact .widen (.atom a) ((Subsort.check_iff _ _).mp h)
  | free f args ih =>
    simp only [checkSort, Bool.and_eq_true, List.all_eq_true] at h
    exact .widen (.free f args (fun i => ih i _ (h.2 i (List.mem_finRange i))))
      ((Subsort.check_iff _ _).mp h.1)
  | comm f a b ia ib =>
    simp only [checkSort, Bool.and_eq_true] at h
    exact .widen (.comm f a b (ia _ h.1.2) (ib _ h.2))
      ((Subsort.check_iff _ _).mp h.1.1)
  | ac f a b ia ib =>
    simp only [checkSort, Bool.and_eq_true] at h
    exact .widen (.ac f a b (ia _ h.1.2) (ib _ h.2))
      ((Subsort.check_iff _ _).mp h.1.1)

/-- Finite variable inventory. Repetitions are harmless for scope closure. -/
def variables : Term sig → List Variable
  | .var v => [v]
  | .atom _ => []
  | .free _ args => (List.ofFn fun i => (args i).variables).flatten
  | .comm _ a b | .ac _ a b => a.variables ++ b.variables

@[simp] theorem mem_variables (t : Term sig) (v : Variable) :
    v ∈ t.variables ↔ t.Occurs v := by
  induction t with
  | var w => simp [variables, Occurs]
  | atom a => simp [variables, Occurs]
  | free f args ih =>
    simp only [variables, List.mem_flatten, List.mem_ofFn, Occurs]
    constructor
    · rintro ⟨vs, ⟨i, rfl⟩, hv⟩
      exact ⟨i, (ih i).mp hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨(args i).variables, ⟨i, rfl⟩, (ih i).mpr hv⟩
  | comm f a b ha hb => simp [variables, Occurs, ha, hb]
  | ac f a b ha hb => simp [variables, Occurs, ha, hb]

end Term

end TamarinAlgebra

namespace TamarinAlgebra.ACRepresentation
variable {sig : Signature}

def fold (f : sig.ACSym) (a : Term sig) : List (Term sig) → Term sig
  | [] => a
  | b :: bs => .ac f a (fold f b bs)

end TamarinAlgebra.ACRepresentation
