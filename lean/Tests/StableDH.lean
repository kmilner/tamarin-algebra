import TamarinAlgebra.Proposers

/-! Instantiate AC exclusion against every rule of the DH presentation.
The product theorem permits arbitrary normalized substitutions, including the
diagonal where both query variables denote the same fresh value. -/
namespace TamarinAlgebra.StableDHTests
open Rewriting Rewriting.ConstructorVariants Rewriting.StableVariants

private inductive F where
  | exp | inv | one | neutral | hash
  deriving DecidableEq

private def ar : F → Nat | .exp => 2 | .inv | .hash => 1 | _ => 0
private abbrev sig : Signature where
  FreeSym := F
  CSym := Empty
  ACSym := Unit
  Atom := Bool
  arity := ar
  inputSort _ _ := .msg
  outputSort _ := .msg
  cSort _ := .msg
  acSort _ := .msg
  atomSort a := if a then .fresh else .pub

private abbrev T := Term sig
private def var (i : Nat) : T := .var ⟨i,.msg⟩
private def exp (a b : T) : T := .free .exp (fun i => if i.val = 0 then a else b)
private def inv (a : T) : T := .free .inv (fun _ => a)
private def one : T := .free .one Fin.elim0
private def neutral : T := .free .neutral Fin.elim0
private def mul (a b : T) : T := .ac () a b

private def rules : List (Equation sig) :=
  let x := var 1; let y := var 2; let z := var 3
  [⟨exp x one, x⟩, ⟨exp (exp x y) z, exp x (mul y z)⟩,
   ⟨exp neutral x, neutral⟩, ⟨mul x one,x⟩,
   ⟨inv (inv x), x⟩, ⟨inv one,one⟩,
   ⟨mul x (inv x),one⟩, ⟨mul (inv x) (inv y), inv (mul x y)⟩,
   ⟨mul (inv (mul x y)) y, inv x⟩,
   ⟨inv (mul (inv x) y), mul x (inv y)⟩,
   ⟨mul x (mul (inv x) y), y⟩,
   ⟨mul (inv x) (mul (inv y) z), mul (inv (mul x y)) z⟩,
   ⟨mul (inv (mul x y)) (mul y z), mul (inv x) z⟩]

private theorem apps (r) (hr : r ∈ rules) : Application r.lhs := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> trivial

private def word : Head sig → UInt64
  | .free .one => 1 | .free .neutral => 2 | .free .exp => 3
  | .free .inv => 4 | .ac _ => 5 | _ => 0

private def factorRow (r : Equation sig) :=
  ((ACRepresentation.flatten () r.lhs).map (RootExclusion.required word)).toArray

private def productRows := (rules.filterMap (fun r =>
  match r.lhs with | .ac _ _ _ => some (factorRow r) | _ => none)).toArray

private theorem productInventory : Buckets rules () word productRows := by
  intro r hr hh
  refine ⟨factorRow r, ?_, ?_⟩
  · apply List.mem_toArray.mpr
    apply List.mem_filterMap.mpr
    refine ⟨r,hr,?_⟩
    cases h : r.lhs <;> rw [h] at hh <;> first | cases hh | rfl
  · intro k hk _
    obtain ⟨t,ht,h⟩ := List.mem_map.mp (List.mem_toArray.mp hk)
    exact ⟨t,ht,h⟩

private def fresh (i : Nat) : T := .var ⟨i,.fresh⟩

private theorem freshImage (i : Nat) (ρ : Substitution sig) :
    ¬Application (ρ.apply (fresh i)) := by
  apply narrow_leaf
  all_goals intro f h; cases h

private theorem freshHead (i : Nat) (ρ : Substitution sig) :
    head (ρ.apply (fresh i)) ≠ .ac () ∧ word (head (ρ.apply (fresh i))) = 0 := by
  have leaf := freshImage i ρ
  cases h : ρ.apply (fresh i) with
  | var | atom => exact ⟨(fun e => by cases e), rfl⟩
  | free | ac | comm => exact False.elim (leaf (by rw [h]; trivial))

private def freeRows (f : F) := (rules.filterMap fun r =>
  match r.lhs with
  | .free g xs => if f = g then some (Array.ofFn fun i => RootExclusion.required word (xs i)) else none
  | _ => none).toArray

private theorem freeInventory (f : F) (p : Fin (ar f) → T) (rhs : T)
    (hm : (⟨.free f p, rhs⟩ : Equation sig) ∈ rules) :
    (Array.ofFn fun i => RootExclusion.required word (p i)) ∈ freeRows f := by
  apply List.mem_toArray.mpr
  exact List.mem_filterMap.mpr ⟨_,hm,by simp⟩

private theorem apply_exp (σ : Substitution sig) (a b : T) :
    σ.apply (exp a b) = exp (σ.apply a) (σ.apply b) := by
  apply congrArg (Term.free (sig := sig) .exp)
  funext i
  change σ.apply (if _ then _ else _) = _
  split <;> rfl

private def towerBindings (i j : Nat) : Substitution sig where
  image v := if v = ⟨1,.msg⟩ then .atom false else if v = ⟨2,.msg⟩ then fresh i
    else if v = ⟨3,.msg⟩ then fresh j else .var v
  support := [⟨1,.msg⟩,⟨2,.msg⟩,⟨3,.msg⟩]
  outside := by intro v h; simp_all
  sorted := by
    intro v
    split <;> rename_i h
    · subst v; exact .widen (HasSort.atom (sig := sig) false) .pub_msg
    · split <;> rename_i h
      · subst v; exact .widen (.var _) .fresh_msg
      · split <;> rename_i h
        · subst v; exact .widen (.var _) .fresh_msg
        · exact .var _

example (i j : Nat) : Step (ruleRoot rules) (exp (exp (.atom false) (fresh i)) (fresh j))
    (exp (.atom false) (mul (fresh i) (fresh j))) := by
  apply Step.root
  let lhs := exp (exp (var 1) (var 2)) (var 3)
  let rhs := exp (var 1) (mul (var 2) (var 3))
  refine ⟨⟨lhs,rhs⟩, ?_, towerBindings i j, ?_, ?_⟩
  · simp [rules,lhs,rhs]
  · simp only [lhs,apply_exp]; rfl
  · simp only [rhs,apply_exp]; rfl

-- Presence of every required head leaves a candidate AC subgroup. Supplying 1 or inv in the subject prevents the corresponding
-- exclusion; repeating a fresh value retains normality.
private def peerSymbols : DHPeer.Symbols sig where
  pow := .exp
  inv := .inv
  one := .one
  neutral := .neutral
  mul := ()
  powArity := rfl
  invArity := rfl
  oneArity := rfl
  neutralArity := rfl
  powInput _ := rfl
  invInput _ := rfl
  powSort := rfl
  invSort := rfl
  oneSort := rfl
  neutralSort := rfl
  mulSort := rfl

private def peerTable : DHPeer.Table peerSymbols where
  rules := rules
  actual _ i := ⟨i.val + 1, .msg⟩
  actualSort _ _ := rfl
  distinct := by intro _ i j h; apply Fin.ext; have e := congrArg Variable.id h; simpa using e
  present := by
    intro k
    cases k <;> simp only [rules, List.mem_cons, List.not_mem_nil,or_false] <;>
      first | exact Or.inl rfl | repeat' first | exact rfl | exact Or.inl rfl | right

-- The original presentation contains all seven schemas used by the decoder.
-- Instantiate every recipe with arbitrary well-sorted terms, including a
-- compound witness that itself contains inverses or exponentiation.
example (env : DHPeer.Slot → T) (typed : ∀ i, HasSort (env i) .msg) (k : DHPeer.Branch) :
    Reduces (ruleRoot rules) ((DHPeer.Expr.pow k.pair.1 DHPeer.r).eval peerSymbols env)
      (k.pair.2.eval peerSymbols env) := peerTable.reaches env typed k


private def extraTable : DHPeer.ExtraTable peerTable where
  actual _ i := ⟨i.val + 1,.msg⟩
  sorted _ _ := rfl
  distinct := by intro _ i j h; apply Fin.ext; have e := congrArg Variable.id h; simpa using e
  present := by
    intro k
    cases k <;> simp only [peerTable,rules,List.mem_cons,List.not_mem_nil,or_false] <;>
      repeat' first | exact rfl | exact Or.inl rfl | right

private theorem powerBucket : DHPeer.PowerBucket peerTable := by
  refine ⟨apps,?_⟩
  intro eq mem hd
  simp only [peerTable,rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact ⟨.expOne,.inl rfl,rfl⟩
    | exact ⟨.tower,.inr (.inl rfl),rfl⟩
    | exact ⟨.neutral,.inr (.inr rfl),rfl⟩
    | cases hd

private theorem inverseBucket : DHPeer.InverseBucket extraTable := by
  refine ⟨apps,?_⟩
  intro eq mem hd
  simp only [peerTable,rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact ⟨.invInv,.inl rfl,rfl⟩
    | exact ⟨.invOne,.inr (.inl rfl),rfl⟩
    | exact ⟨.pull,.inr (.inr rfl),rfl⟩
    | cases hd

example (v r : T) (hr : HasSort r .msg) (norm : Normal (ruleRoot rules) (inv (mul v r))) :
    Normal (ruleRoot rules) (inv v) := inverseBucket.shrink hr norm

example (a e : T) (ha : HasSort a .msg) (he : HasSort e .msg) :
    Normal (ruleRoot rules) (exp a e) ↔ Normal (ruleRoot rules) a ∧ Normal (ruleRoot rules) e ∧
      head a ≠ .free .exp ∧ head a ≠ .free .neutral ∧ head e ≠ .free .one := powerBucket.normal_iff ha he

example :
    let x : Variable := ⟨0,.msg⟩
    let subject := mul (.var x) (.atom true)
    let pattern := mul (.var x) (.atom false)
    CompleteSet [⟨subject,pattern⟩] [] ∧ ¬ACUnifierExclusion.Refuted subject pattern := by
  intro x subject pattern
  constructor
  · apply (complete_empty_iff _).mpr
    rintro ⟨σ,sol⟩
    have e : EquivB (.ac () (σ.image x) (.atom true)) (.ac () (σ.image x) (.atom false)) :=
      sol _ List.mem_cons_self
    cases (EquivB.ac_cancel_left (sig := sig) () e).head_eq
  · intro no
    let ρ := Substitution.binding x (.atom false : T) (.widen (.atom _) .pub_msg)
    let τ := Substitution.binding x (.atom true : T) (.widen (.atom _) .fresh_msg)
    apply no.incompatible ρ τ
    change EquivB (.ac () (ρ.image x) (.atom true)) (.ac () (τ.image x) (.atom false))
    simp only [ρ,τ,Substitution.binding_image_self]
    exact .ac_swap _ _ _

-- A whole-product miss can coexist with an actual reduction at a strict
-- subbag. All factors are distinct positions; the repeated name matters.
example :
    let a : T := .atom true
    let b : T := .atom false
    let pattern := mul a b
    let whole := mul pattern a
    CompleteSet [⟨whole,pattern⟩] [] ∧ ¬ Normal (ruleRoot [⟨pattern,a⟩]) whole := by
  intro a b pattern whole
  constructor
  · apply (complete_empty_iff _).mpr
    rintro ⟨σ,sol⟩
    have e := (Cancellation.flatten_equiv () (sol _ List.mem_cons_self)).length_eq
    change (Cancellation.flatten () (.ac () (.ac () a b) a)).length =
      (Cancellation.flatten () (.ac () a b)).length at e
    simp [a,b,Cancellation.flatten] at e
  · intro norm
    apply norm (mul a a)
    exact ⟨_,_,.refl _,.ac_left () a (.root ⟨_,List.mem_cons_self,.identity,rfl,rfl⟩),.refl _⟩

end TamarinAlgebra.StableDHTests
