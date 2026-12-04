import TamarinAlgebra.Theory.DH.DHGroupExistence
import TamarinAlgebra.Theory.DH.DHSignedMatrix

/-! Child-first staging for signed exponent expressions and powers. The source
may reduce in any order, including tower flattening before either operand
normalizes. A normal base may be a previous power or the neutral element. -/
namespace TamarinAlgebra.Rewriting.DHPeer.Staging
open ConstructorVariants Cancellation DHTower
variable {m : Nat} {sig : Signature} {s : Symbols sig} {T : Table s} {E : ExtraTable T}

def Signed (s : Symbols sig) (R : Root sig) (t : Term sig) :=
  ∀ k, ∃ z, Balance.read s R k t = some z

private theorem mul_sorted {a b : Term sig} (l : HasSort a .msg) (r : HasSort b .msg) :
    HasSort (s.product.mul a b) .msg := s.mulSort ▸ HasSort.ac _ _ _ (s.mulSort ▸ l) (s.mulSort ▸ r)

theorem signed_mul {R : Root sig} {x y : Term sig} (l : Signed s R x) (r : Signed s R y) :
    Signed s R (s.product.mul x y) := by
  intro k
  obtain ⟨i,hi⟩ := l k
  obtain ⟨j,hj⟩ := r k
  exact ⟨i+j,by rw [Balance.read_mul,hi,hj]; rfl⟩

theorem signed_inv {R : Root sig} {x : Term sig} (h : Signed s R x) :
    Signed s R (s.product.inv x) := by
  intro k
  obtain ⟨i,hi⟩ := h k
  exact ⟨-i,by rw [Balance.read_inv,hi]; rfl⟩

private theorem pow_red {R : Root sig} {a x b y : Term sig} (l : Reduces R a b) (r : Reduces R x y) :
    Reduces R (s.power a x) (s.power b y) := by
  apply Reduces.free; intro i; split <;> assumption

private def triple (x y z : Term sig) (i : Fin 3) := if i = 0 then x else if i = 1 then y else z

private theorem typed3 {x y z : Term sig} (hx : HasSort x .msg) (hy : HasSort y .msg)
    (hz : HasSort z .msg) : ∀ i, HasSort (triple x y z i) .msg := by
  intro i; unfold triple; split <;> first | assumption | split <;> assumption

/-- Two arbitrary normal message arguments give a reachable normal power.
When the base is a previous power, its old and new signed exponents can
cancel to the unit, recovering the original base. -/
theorem power_exists (table : Balance.Inventory E) (pow : PowerBucket T) {base e : Term sig}
    (sb : HasSort base .msg) (se : HasSort e .msg)
    (nb : Normal (ruleRoot T.rules) base) (ne : Normal (ruleRoot T.rules) e) :
    ∃ v, NormalForm (ruleRoot T.rules) (s.power base e) v := by
  suffices ∃ v, Reduces (ruleRoot T.rules) (s.power base e) v ∧
      Normal (ruleRoot T.rules) v ∧ HasSort v .msg by
    obtain ⟨v,r,n,h⟩ := this
    exact ⟨v,r,n,fun _ hs => .widen h (s.powSort ▸ Term.rootSort_le hs)⟩
  by_cases unit : head e = .free s.one
  · obtain rfl : e = s.product.one := nullary s.oneArity unit
    exact ⟨base,T.fire .expOne (fun _ => base) (fun _ => sb),nb,sb⟩
  by_cases neutral : head base = .free s.neutral
  · obtain rfl : base = s.neutralTerm := nullary s.neutralArity neutral
    exact ⟨_,T.fire .neutral (fun _ => e) (fun _ => se),nb,sb⟩
  by_cases previous : head base = .free s.pow
  · obtain ⟨b,p,rfl⟩ := splitPower s previous
    obtain ⟨tb,tp⟩ := pow_types sb
    obtain ⟨normalB,normalP,plain,nonneutral,_⟩ := (pow.normal_iff tb tp).mp nb
    have signed := signed_mul (fun k => Balance.defined s _ k normalP) (fun k => Balance.defined s _ k ne)
    obtain ⟨n,red,nn,tn⟩ := table.normal_exists (mul_sorted tp se) (signed _)
    have tower : Reduces (ruleRoot T.rules) (s.power (s.power b p) e) (s.power b (s.product.mul p e)) :=
      T.fire .tower _ (typed3 tb tp se)
    have result := tower.trans (pow_red (.basis (.refl b)) red)
    by_cases cancel : head n = .free s.one
    · obtain rfl : n = s.product.one := nullary s.oneArity cancel
      exact ⟨b,result.trans (T.fire .expOne (fun _ => b) (fun _ => tb)),normalB,tb⟩
    · exact ⟨s.power b n,result,(pow.normal_iff tb tn).mpr ⟨normalB,nn,plain,nonneutral,cancel⟩,
        powerSorted tb tn⟩
  · exact ⟨_,.basis (.refl _),(pow.normal_iff sb se).mpr ⟨nb,ne,previous,neutral,unit⟩,powerSorted sb se⟩

end TamarinAlgebra.Rewriting.DHPeer.Staging
