import TamarinProposers

namespace Tamarin.Rewriting.OpenNarrowingTests
open Pairing (signature PTerm PSubst Symbol)

def two {α : Type} (a b : α) (i : Fin 2) := if i = 0 then a else b

abbrev encSym : Symbol := .other 70 2
abbrev decSym : Symbol := .other 71 2
abbrev forkSym : Symbol := .other 72 0
def enc (m k : PTerm) : PTerm := .free encSym (two m k)
def dec (s k : PTerm) : PTerm := .free decSym (two s k)
def fork : PTerm := .free forkSym Fin.elim0
def atom (n : Nat) : PTerm := .atom (n, .msg)
def m : Variable := ⟨0, .msg⟩
def k : Variable := ⟨1, .msg⟩

def nonlinear : Equation signature := ⟨dec (enc (.var m) (.var k)) (.var k), .var m⟩
def left : Equation signature := ⟨fork, atom 0⟩
def right : Equation signature := ⟨fork, atom 1⟩
def table := [nonlinear, left, right]
abbrev R := ruleRoot table

theorem app_heads : ∀ r ∈ table, ConstructorVariants.Application r.lhs := by
  intro r h
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> trivial

theorem normal_atom (n : Nat) : Normal R (atom n) := by
  obtain ⟨hn, hc⟩ := ConstructorVariants.constructor_normal table app_heads
  exact hc (atom n) (by simp [atom, ConstructorVariants.operators]) Substitution.identity hn

private theorem subst_bin (s : Symbol) (hs : signature.arity s = 2) (a b : PTerm)
    (σ : PSubst) :
    σ.apply (.free s (fun i => two a b (i.cast hs))) =
      .free s (fun i => two (σ.apply a) (σ.apply b) (i.cast hs)) := by
  change @Term.free signature s _ = Term.free s _
  congr 1; funext i; by_cases h : i.cast hs = 0 <;> simp [two, h, Substitution.apply]

@[simp] theorem apply_dec (σ : PSubst) (a b : PTerm) :
    σ.apply (dec a b) = dec (σ.apply a) (σ.apply b) := subst_bin _ rfl _ _ _
@[simp] theorem apply_enc (σ : PSubst) (a b : PTerm) :
    σ.apply (enc a b) = enc (σ.apply a) (σ.apply b) := subst_bin _ rfl _ _ _

theorem fires (a b : PTerm) (ha : HasSort a .msg) (hb : HasSort b .msg) :
    R (dec (enc a b) b) a := by
  let σ := Pairing.parameters m k a b ha hb
  refine ⟨nonlinear, by simp [table], σ, ?_, ?_⟩
  · change _ = σ.apply (dec (enc (.var m) (.var k)) (.var k))
    rw [apply_dec, apply_enc]
    change dec (enc a b) b = dec (enc (σ.image m) (σ.image k)) (σ.image k)
    simp [σ, Pairing.parameters, m, k]
  · change _ = σ.image m
    simp [σ, Pairing.parameters]

-- Matching must use one shared key, but keys may be equal modulo AC.
example (a b : PTerm) (ha : HasSort a .msg) (hb : HasSort b .msg) :
    StepModulo R (dec (enc (atom 0) (.ac 0 a b)) (.ac 0 b a)) (atom 0) := by
  let crypt := enc (atom 0) (.ac 0 a b)
  refine ⟨dec crypt (.ac 0 a b), _, EquivB.free _ _ _ ?_, .root ?_, .refl _⟩
  · intro i; change EquivB (two crypt (.ac 0 b a) i) (two crypt (.ac 0 a b) i)
    by_cases h : i = 0
    · simp [two, h]; exact .refl _
    · simp [two, h]; exact EquivB.ac_swap (sig := signature) 0 b a
  · exact fires _ _ (.atom _) (.ac _ _ _ ha hb)

private theorem enc_inj_key {p q a b : PTerm} (he : EquivB (enc p a) (enc q b)) :
    EquivB a b := by simpa [two] using (Matching.free_equiv_iff _ _ _).mp he 1

-- Independent fresh variables for the two occurrences of k would admit
-- this mismatched instance. No root rewrite modulo B can fire there.
theorem same_key {p a b u : PTerm} {ys}
    (he : EquivB (dec (enc p a) b) (.free decSym ys)) (hr : R (.free decSym ys) u) :
    EquivB a b := by
  obtain ⟨r, hm, σ, h, _⟩ := hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change _ = σ.apply (dec (enc (.var m) (.var k)) (.var k)) at h
    rw [apply_dec, apply_enc] at h
    rw [h] at he
    have ch := (Matching.free_equiv_iff _ _ _).mp he
    have hk := enc_inj_key (show EquivB (enc p a) (enc (σ.image m) (σ.image k)) from
      by simpa [two, Substitution.apply, Term.subst] using ch 0)
    exact hk.trans (show EquivB b (σ.image k) from by simpa [two, Substitution.apply, Term.subst] using ch 1).symm
  · cases congrArg ConstructorVariants.head h
  · cases congrArg ConstructorVariants.head h

theorem mismatch_normal : Normal R (dec (enc (atom 0) (atom 1)) (atom 2)) := by
  apply normal_free_no_root
  · intro i; change Normal R (two (enc (atom 0) (atom 1)) (atom 2) i)
    by_cases h : i = 0
    · simp only [two, h, ↓reduceIte]
      obtain ⟨hn, hc⟩ := ConstructorVariants.constructor_normal table app_heads
      apply (Substitution.apply_identity _ ▸ hc _ _ Substitution.identity hn)
      simp [ConstructorVariants.operators, enc, two, atom, ConstructorVariants.ruleHeads,
        table, nonlinear, left, right, ConstructorVariants.head, dec, fork, headModel,
        Model.eval, decSym, encSym, forkSym]
      change ¬(Head.free encSym : Head signature) ∈ [.free decSym, .free forkSym, .free forkSym]
      simp [encSym, decSym, forkSym]
    · simp only [two, h, ↓reduceIte]; exact normal_atom _
  · intro ys hy u hu
    have he := same_key (.free _ _ _ hy) hu
    have hk : (1 : Nat) = 2 := congrArg Prod.fst (Head.atom.inj he.head_eq)
    contradiction

example : ¬ NormalForm R (dec (enc (atom 0) (atom 1)) (atom 2)) (atom 0) := by
  intro nf
  exact nomatch (normal_reduces_equiv nf.1 mismatch_normal).head_eq

-- A normalized substitution cannot put a message constructor into a fresh
-- or node variable. The same exclusion already follows from sorting alone.
example (σ : PSubst) (v : Variable) (s : v.sort = .fresh ∨ v.sort = .node) (a b : PTerm) :
    ¬ EquivB (σ.image v) (enc a b) := by
  intro h
  have hs := Term.rootSort_le (σ.sorted v)
  rw [Term.rootSort_equiv h] at hs
  rcases s with s | s <;> rw [s] at hs <;> cases hs

-- The unrelated symbol has two incomparable normal forms in this very table.
example : ∃ u v, StepModulo R fork u ∧ Normal R u ∧
    StepModulo R fork v ∧ Normal R v ∧ ¬ EquivB u v := by
  have step (r : Equation signature) (hm : r ∈ table) (hl : r.lhs = fork) :
      StepModulo R fork r.rhs := by
    refine ⟨_, _, .refl _, .root ⟨r, hm, Substitution.identity, ?_, ?_⟩, .refl _⟩
    · simp [hl]
    · simp
  refine ⟨_, _, step left (by simp [table]) rfl, normal_atom 0,
    step right (by simp [table]) rfl, normal_atom 1, ?_⟩
  intro h
  have he : (0 : Nat) = 1 := congrArg Prod.fst (Head.atom.inj h.head_eq)
  contradiction

def p := two (enc (.var m) (.var k)) (.var k)
def x (i : Fin 2) : Variable := ⟨i.val + 10, .msg⟩

abbrev schema : OpenNarrowing.Schema signature where
  d := decSym
  p := p
  z := m
  x := x
  distinct := by intro i j h; apply Fin.ext; exact Nat.add_right_cancel (congrArg Variable.id h)
  inputSort := fun _ => .refl _
  typed := by
    intro i; change HasSort (p i) .msg
    by_cases hi : i = 0
    · simp [p, two, hi]; apply HasSort.free
      intro j; by_cases hj : j = 0 <;> simp [two, hj] <;> exact HasSort.var _
    · simp [p, two, hi]; exact .var _
  resultSort := .refl _
  pattern_mem := by
    intro i; by_cases hi : i = 0
    · simp [p, two, hi]; apply RulePattern.Free.free
      intro j; by_cases hj : j = 0 <;> simp [two, hj] <;> exact .var _
    · simp [p, two, hi]; exact .var _
  rigid := ⟨0, by trivial⟩
  outputOccurs := ⟨0, 0, rfl⟩

def noRename : VariablePermutation where
  forward := id
  backward := id
  support := []
  outside := by intros; rfl
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  sorted := fun _ => rfl

def packed : List (Option schema.Index) := [some 0, none, some 1, none]
def avoid := [x 0, x 1]

-- Both occurrences of the open application must share the very same
-- instantiation with the separately observed ciphertext and key.
end Tamarin.Rewriting.OpenNarrowingTests

namespace Tamarin.Rewriting.OpenNarrowingTests
open Pairing (signature PTerm Symbol)

private abbrev verifySym : Symbol := .other 73 3
private abbrev keySym : Symbol := .other 74 1
private abbrev truthSym : Symbol := .other 75 0
private def truth : PTerm := .free truthSym Fin.elim0
private def keyOf (t : PTerm) : PTerm := .free keySym (fun _ => t)
private def verifyArgs (a b : PTerm) : Fin 3 → PTerm :=
  Fin.cases (enc a b) (two a (keyOf b))
private def localKey (k : UInt64) : Variable := ⟨k.toNat, .msg⟩

-- The concrete signature rule checks both the message and the signing key;
-- the selected leaf certifies consistency but the result is the literal true.
-- The same theorem admits compound subject terms without enumerating them.
end Tamarin.Rewriting.OpenNarrowingTests
