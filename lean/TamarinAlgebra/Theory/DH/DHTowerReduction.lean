import TamarinAlgebra.Theory.DH.DHTower

/-! Replay a cancellation mask using the active Tamarin rewrite equations.
Every selected occurrence is grouped into one nonempty term before firing
the shared cancellation root. Extra factors need no syntactic restrictions
for the reduction to hold. -/
namespace TamarinAlgebra.Rewriting.DHTower
open DHPeer Cancellation ConstructorVariants
variable {sig : Signature} {s : Symbols sig} {T : Table s}

def sorted (x : Option (Term sig)) : Prop := ∀ u, x = some u → HasSort u .msg

theorem packed_sorted {ts : List (Term sig)} (hs : ∀ t ∈ ts, HasSort t .msg) :
    sorted (packed s ts) := by
  intro t ht
  cases ts with
  | nil => cases ht
  | cons a as =>
    cases ht
    exact s.mulSort ▸ ACRepresentation.fold_hasSort _ _ _ (s.mulSort ▸ hs a List.mem_cons_self)
      (fun u hu => s.mulSort ▸ hs u (List.mem_cons_of_mem _ hu))

theorem packed_factors_normal {E : ExtraTable T} (mul : MulBucket E) {ts : List (Term sig)} {prod}
    (pack : packed s ts = some prod) (factors : ∀ x ∈ ts, Factor s x)
    (norm : ∀ x ∈ ts, Normal (ruleRoot T.rules) x) :
    Normal (ruleRoot T.rules) prod ∧ head prod ≠ .free s.one := by
  classical
  have bag := bag_factors s ts factors
  rw [pack] at bag
  change Cancellation.flatten s.mul prod = ts.map classOf at bag
  have absent (u : Term sig) (no : ∀ t ∈ ts, ¬ EquivB t u) : classOf u ∉ ts.map classOf := by
    rintro mem
    obtain ⟨a,h,eq⟩ := List.mem_map.mp mem
    exact no a h (Quotient.exact eq)
  have noInv (u) := absent (s.product.inv u) (fun a h eq => (factors a h).nonInv eq.head_eq)
  have noUnit := absent s.product.one (fun a h eq => (factors a h).nonUnit eq.head_eq)
  have clean : DHProduct.Clean s.product (Cancellation.flatten s.mul prod) := by
    rw [bag]
    exact ⟨noUnit,fun n _ _ perm => noInv n (perm.mem_iff.mpr List.mem_cons_self),
      fun n h => False.elim (noInv n h)⟩
  constructor
  · apply clean.normal E.presentation.unitFactor E.presentation.invFactor _ mul.inventory
    intro child hc
    have mem : classOf child ∈ Cancellation.flatten s.mul prod := by
      rw [DHProduct.classes]; exact List.mem_map_of_mem hc
    obtain ⟨x,h,eq⟩ := List.mem_map.mp (bag ▸ mem)
    exact (normal_equiv _ (Quotient.exact eq)).mp (norm x h)
  · intro unit
    obtain rfl : prod = s.product.one := nullary s.oneArity unit
    exact noUnit (bag ▸ List.mem_cons_self)

end TamarinAlgebra.Rewriting.DHTower
