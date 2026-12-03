import TamarinAlgebra.Theory.DH.DHTowerCoverage
import TamarinAlgebra.Theory.DH.DHPeerSymbolic

/-! Normality of symbolic base images and predicted values, independently of
instruction order or variable naming. All products below admit arbitrary
length and repeated positive factors. -/
namespace TamarinAlgebra.Rewriting.DHTower
open DHPeer ConstructorVariants Cancellation
variable {sig : Signature} {s : Symbols sig} {T : Table s} {E : ExtraTable T}

structure Positive (s : Symbols sig) (R : Root sig) (t : Term sig) : Prop where
  typed : HasSort t .msg
  normal : Normal R t
  noUnit : classOf s.product.one ∉ Cancellation.flatten s.mul t
  noInv : ∀ u, classOf (s.product.inv u) ∉ Cancellation.flatten s.mul t

abbrev Pos (s : Symbols sig) (R : Root sig) (x : Option (Term sig)) :=
  ∀ t, x = some t → Positive s R t

theorem Positive.packed (mul : MulBucket E) {ts : List (Term sig)} (typed : ∀ t ∈ ts, HasSort t .msg)
    (normal : ∀ t ∈ ts, Normal (ruleRoot T.rules) t) (factor : ∀ t ∈ ts, Factor s t) :
    Pos s (ruleRoot T.rules) (packed s ts) := by
  intro t h
  have hh := bag_factors s ts factor
  rw [h] at hh
  change Cancellation.flatten s.mul t = _ at hh
  apply Positive.mk (packed_sorted typed t h) (packed_factors_normal mul h factor normal).1
  · intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (hh ▸ mem)
    exact (factor _ ha).nonUnit (Quotient.exact eq).head_eq
  · intro u mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (hh ▸ mem)
    exact (factor _ ha).nonInv (Quotient.exact eq).head_eq

private theorem invNotOne (s : Symbols sig) (t : Term sig) : head (s.product.inv t) ≠ .free s.one := by
  intro eq; have ar := s.invArity; rw [Head.free.inj eq,s.oneArity] at ar; contradiction

private theorem invTyped {t : Term sig} (h : HasSort t .msg) : HasSort (s.product.inv t) .msg := by
  rw [← s.invSort]; apply HasSort.free; intro i; simpa [s.invInput] using h

private theorem mixed_clean {p n : Term sig} (hp : Positive s (ruleRoot T.rules) p)
    (hn : Positive s (ruleRoot T.rules) n)
    (apart : ∀ k ∈ Cancellation.flatten s.mul n, k ∉ Cancellation.flatten s.mul p) :
    DHProduct.Clean s.product (Cancellation.flatten s.mul (s.product.mul p (s.product.inv n))) := by
  classical
  let ps := Cancellation.flatten s.mul p
  let key (a : Term sig) := classOf (s.product.inv a)
  change DHProduct.Clean s.product (Cancellation.flatten s.mul (.ac s.mul p (s.product.inv n)))
  rw [Cancellation.flatten_ac]
  change DHProduct.Clean s.product (ps ++ [key n])
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact hp.noUnit h
    · exact invNotOne s n (Quotient.exact (List.mem_singleton.mp h)).head_eq.symm
  · intro x y rest perm
    let isNeg (v : Class sig) := decide (∃ a, v = key a)
    have hit (a) : isNeg (key a) = true := decide_eq_true ⟨a,rfl⟩
    have clear : ps.countP isNeg = 0 := List.countP_eq_zero.mpr (by
      intro v hv test
      obtain ⟨a,rfl⟩ := of_decide_eq_true test
      exact hp.noInv a hv)
    have num := perm.countP_eq isNeg
    change (ps ++ [key n]).countP isNeg = (key x :: key y :: rest).countP isNeg at num
    simp [List.countP_append,clear,hit] at num
  · intro x hx k hk h
    obtain eq := List.mem_singleton.mp ((List.mem_append.mp hx).resolve_left (hp.noInv x))
    have arg : EquivB x n :=
      (Matching.free_equiv_iff ..).mp (Quotient.exact eq) ⟨0,by rw [s.invArity]; decide⟩
    have mem := (Cancellation.flatten_equiv s.mul arg).mem_iff.mp hk
    rcases List.mem_append.mp h with h|h
    · exact apart k mem h
    · obtain rfl := List.mem_singleton.mp h
      exact hn.noInv n mem

theorem assembled_normal (mul : MulBucket E) (inv : InverseBucket E)
    (unit : Normal (ruleRoot T.rules) s.product.one) {p n}
    (hp : Pos s (ruleRoot T.rules) p) (hn : Pos s (ruleRoot T.rules) n)
    (apart : ∀ k ∈ Balance.bag s n, k ∉ Balance.bag s p) :
    HasSort (Balance.assemble s p n) .msg ∧ Normal (ruleRoot T.rules) (Balance.assemble s p n) ∧
    (head (Balance.assemble s p n) = .free s.one → p = none ∧ n = none) := by
  have neg {t : Term sig} (h : Positive s (ruleRoot T.rules) t) :=
    inv.normal_positive h.normal h.noUnit h.noInv
  cases p with
  | none => cases n with
    | none =>
      exact ⟨by rw [← s.oneSort]; apply HasSort.free; exact fun i => Fin.elim0 (s.oneArity ▸ i),unit,by simp⟩
    | some n =>
      exact ⟨invTyped (hn _ rfl).typed,neg (hn _ rfl),fun e => False.elim (invNotOne s n e)⟩
  | some p => cases n with
    | none =>
      refine ⟨(hp _ rfl).typed,(hp _ rfl).normal,fun h => ?_⟩
      obtain rfl : p = s.product.one := nullary s.oneArity h
      exact False.elim ((hp _ rfl).noUnit List.mem_cons_self)
    | some n =>
      exact ⟨s.mulSort ▸ HasSort.ac _ _ _ (s.mulSort ▸ (hp _ rfl).typed)
        (s.mulSort ▸ invTyped (hn _ rfl).typed),cleanMul mul (mixed_clean (hp _ rfl) (hn _ rfl) apart)
        (hp _ rfl).normal (neg (hn _ rfl)),fun e => by cases e⟩

theorem powerSorted {a e : Term sig} (ha : HasSort a .msg) (he : HasSort e .msg) :
    HasSort (s.power a e) .msg := by
  rw [← s.powSort]; apply HasSort.free; intro i; rw [s.powInput]; split <;> assumption

end TamarinAlgebra.Rewriting.DHTower
