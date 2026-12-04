import TamarinAlgebra.Theory.Xor.XorRules

/-! A packed query may observe either input or their XOR repeatedly, in any
order. One instantiation must cover the whole tuple and both variable images. -/
namespace TamarinAlgebra.Rewriting.FreshXor
variable {sig : Signature}

/-- Arbitrarily many binary XORs in one tuple may share any Fresh
variables. Uniqueness of each normalized value holds independently of the
algorithm that enumerates their jointly correlated substitutions. -/
inductive Observation (f : sig.ACSym) : Term sig → Prop where
  | name (v : Variable) : Observation f (.var v)
  | pair (x y : Variable) (sx : x.sort = .fresh) (sy : y.sort = .fresh) :
      Observation f (.ac f (.var x) (.var y))

/-- Uniqueness for each observed component under an arbitrary common
normalized substitution. This supplies the uniqueness premise of the
generic family join, including when distinct edges share a fresh variable. -/
theorem Observation.unique {T : Table sig} {t : Term sig} (obs : Observation T.f t)
    (ρ : Substitution sig) (hn : Normalized T.R ρ) {u v : Term sig}
    (hu : NormalForm T.R (ρ.apply t) u) (hv : NormalForm T.R (ρ.apply t) v) : EquivB u v := by
  cases obs with
  | name w => exact (normal_reduces_equiv hu.1 (hn w)).symm.trans (normal_reduces_equiv hv.1 (hn w))
  | pair x y sx sy =>
    have hx : HasSort (ρ.image x) .fresh := sx ▸ ρ.sorted x
    have hy : HasSort (ρ.image y) .fresh := sy ▸ ρ.sorted y
    change NormalForm _ (.ac T.f (ρ.image x) (ρ.image y)) _ at hu hv
    by_cases eq : ρ.image x = ρ.image y
    · rw [← eq] at hu hv
      exact (T.duplicate_unique hx (hn x) hu).trans (T.duplicate_unique hx (hn x) hv).symm
    · have normal := T.distinct_normal hx hy (hn x) (hn y) eq
      exact (normal_reduces_equiv hu.1 normal).symm.trans (normal_reduces_equiv hv.1 normal)

end TamarinAlgebra.Rewriting.FreshXor
