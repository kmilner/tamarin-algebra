import TamarinAlgebra.Theory.DH.DHPeerProduct
import TamarinAlgebra.Variants.StableVariants

/-! Normality of the symbolic DH peer branches follows from the actual
power, inverse, and multiplication buckets and the distinct witness names. -/
namespace TamarinAlgebra.Rewriting.DHPeer
open ConstructorVariants Cancellation DHProduct
variable {sig : Signature} {s : Symbols sig} {T : Table s} {E : ExtraTable T}

private structure Positive (s : Symbols sig) (t : Term sig) : Prop where
  unit : classOf s.product.one ∉ Cancellation.flatten s.mul t
  inverse : ∀ n, classOf (s.product.inv n) ∉ Cancellation.flatten s.mul t

private theorem positiveInv {t : Term sig} (bucket : InverseBucket E) (positive : Positive s t)
    (nt : Normal (ruleRoot T.rules) t) : Normal (ruleRoot T.rules) (s.product.inv t) := by
  apply normal_free_no_root (fun _ => nt)
  rintro ys hy out ⟨eq,mem,σ,hp,_⟩
  have here : head eq.lhs = .free s.inv :=
    (instance_head eq (bucket.1 eq mem) σ).symm.trans (congrArg head hp).symm
  obtain ⟨k,hk,rfl⟩ := bucket.2 eq mem here
  let env (i : Fin 3) := σ.apply (.var (E.actual k i))
  have key : EquivB (s.product.inv t) (k.equation.1.eval s env) := by
    have align : EquivB (s.product.inv t) (.free s.inv ys) := .free _ _ _ hy
    rw [hp] at align
    simpa [ExtraRule.instantiate, Expr.subst_eval,env] using align
  let i : Fin (sig.arity s.inv) := ⟨0,by rw [s.invArity]; decide⟩
  rcases hk with rfl|rfl|rfl
  · have arg : EquivB t (s.product.inv (env 0)) := (Matching.free_equiv_iff ..).mp key i
    exact positive.inverse _ ((Cancellation.flatten_equiv s.mul arg).mem_iff.mpr (List.mem_singleton_self _))
  · have arg : EquivB t s.product.one := (Matching.free_equiv_iff ..).mp key i
    exact positive.unit ((Cancellation.flatten_equiv s.mul arg).mem_iff.mpr (List.mem_singleton_self _))
  · have arg : EquivB t (.ac s.mul (s.product.inv (env 0)) (env 1)) := (Matching.free_equiv_iff ..).mp key i
    apply positive.inverse (env 0) ((Cancellation.flatten_equiv s.mul arg).mem_iff.mpr ?_)
    rw [Cancellation.flatten_ac]
    exact List.mem_append_left _ (List.mem_singleton_self _)

/-- Any irreducible product without units or inverse factors remains normal
under a single outer inversion in the active DH inventory. -/
theorem InverseBucket.normal_positive (bucket : InverseBucket E) {t : Term sig}
    (nt : Normal (ruleRoot T.rules) t) (noUnit : classOf s.product.one ∉ Cancellation.flatten s.mul t)
    (noInv : ∀ u, classOf (s.product.inv u) ∉ Cancellation.flatten s.mul t) :
    Normal (ruleRoot T.rules) (s.product.inv t) :=
  positiveInv bucket ⟨noUnit,noInv⟩ nt

end TamarinAlgebra.Rewriting.DHPeer
