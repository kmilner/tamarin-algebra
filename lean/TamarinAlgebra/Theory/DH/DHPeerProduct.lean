import TamarinAlgebra.Theory.DH.DHPeerInverse
import TamarinAlgebra.Theory.DH.DHBase

namespace TamarinAlgebra.Rewriting.DHPeer
open ConstructorVariants DHProduct
variable {sig : Signature} {s : Symbols sig}

private def triple (u v w : Term sig) (i : Fin 3) := if i = 0 then u else if i = 1 then v else w

private theorem typed3 {u v w : Term sig} (hu : HasSort u .msg) (hv : HasSort v .msg) (hw : HasSort w .msg) :
    ∀ i, HasSort (triple u v w i) .msg := by
  intro i; unfold triple; split <;> first | assumption | split <;> assumption

/-- Syntactic operations and the six simplifying multiplication rules needed
to extract signed-factor conditions directly from the original presentation. -/
theorem ExtraTable.presentation {T : Table s} (E : ExtraTable T) : Presentation s.product (ruleRoot T.rules) where
  multSort := s.mulSort
  invFactor _ := rfl
  unitFactor := rfl
  invCongr eq := .free _ _ _ (fun _ => eq)
  invChild _ h := by
    let i : Fin (sig.arity s.inv) := ⟨0,by rw [s.invArity]; decide⟩
    have ht := Term.checkSort_complete h
    simp only [Symbols.product,Term.checkSort,Bool.and_eq_true,List.all_eq_true] at ht
    exact s.invInput i ▸ Term.checkSort_sound _ _ (ht.2 i (List.mem_finRange i))
  invLarger t := by
    change _ < (List.ofFn (fun _ : Fin (sig.arity s.inv) => FiniteOccurs.nodes t)).sum + 1
    have ar := s.invArity
    generalize sig.arity s.inv = m at ar ⊢
    have h : m = 1 := by assumption
    subst m
    simp [List.ofFn_succ]
  unitRule _ hx := E.fireRoot .mulOne _ (typed3 hx hx hx)
  joinRule _ _ hx hy := E.fireRoot .join _ (typed3 hx hy hx)
  roots := {
    direct := fun _ hx => T.fireRoot .inverse _ (typed3 hx hx hx)
    extra := fun _ _ hx hy => T.fireRoot .inverseRest _ (typed3 hx hy hy)
    inside := fun _ _ hx hy => T.fireRoot .inside _ (typed3 hx hy hy)
    both := fun _ _ _ hx hy hz => T.fireRoot .insideRest _ (typed3 hx hy hz)
  }

/-- Multiplication has seven left-hand sides, four from the basic
cancellation table and three supplementary equations. -/
def MulBucket {T : Table s} (E : ExtraTable T) : Prop :=
  (∀ eq ∈ T.rules, Application eq.lhs) ∧ ∀ eq ∈ T.rules, head eq.lhs = .ac s.mul →
    (∃ k : Rule, (k = .inverse ∨ k = .inverseRest ∨ k = .inside ∨ k = .insideRest) ∧
      eq = k.instantiate s (fun i => .var (T.actual k i))) ∨
    (∃ k : ExtraRule, (k = .mulOne ∨ k = .join ∨ k = .joinRest) ∧
      eq = k.instantiate s (fun i => .var (E.actual k i)))

theorem MulBucket.inventory {T : Table s} {E : ExtraTable T} (bucket : MulBucket E) :
    ∀ p q, head p = .ac s.product.mult → ruleRoot T.rules p q → MulPattern s.product p := by
  rintro _ _ hd ⟨eq,mem,σ,rfl,rfl⟩
  have here := (instance_head eq (bucket.1 eq mem) σ).symm.trans hd
  rcases bucket.2 eq mem here with ⟨k,tag,rfl⟩ | ⟨k,tag,rfl⟩
  · simp only [Rule.instantiate,Expr.subst_eval]
    rcases tag with rfl|rfl|rfl|rfl
    · exact .cancel _
    · exact .cancelRest _ _
    · exact .inside _ _
    · exact .insideRest _ _ _
  · simp only [ExtraRule.instantiate,Expr.subst_eval]
    rcases tag with rfl|rfl|rfl
    · exact .unit _
    · exact .inverses _ _
    · exact .inversesRest _ _ _

theorem cleanMul {T : Table s} {E : ExtraTable T} (bucket : MulBucket E) {u v : Term sig}
    (c : Clean s.product (Cancellation.flatten s.mul (s.product.mul u v)))
    (nu : Normal (ruleRoot T.rules) u) (nv : Normal (ruleRoot T.rules) v) :
    Normal (ruleRoot T.rules) (s.product.mul u v) := by
  classical
  apply c.normal E.presentation.unitFactor E.presentation.invFactor _ bucket.inventory
  intro z hz
  change z ∈ ACRepresentation.flatten s.mul (.ac s.mul u v) at hz
  rcases List.mem_append.mp (by simpa [ACRepresentation.flatten] using hz) with h|h
  · exact ((subgroup_normal_iff s.mul u).mp nu).1 _ h
  · exact ((subgroup_normal_iff s.mul v).mp nv).1 _ h

end TamarinAlgebra.Rewriting.DHPeer
