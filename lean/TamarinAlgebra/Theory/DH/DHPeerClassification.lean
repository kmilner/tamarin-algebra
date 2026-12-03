import TamarinAlgebra.Theory.DH.DHPeer
import TamarinAlgebra.Theory.DH.DHProduct
import TamarinAlgebra.Core.SortClash

namespace TamarinAlgebra.Rewriting.DHPeer
variable {sig : Signature}

def Symbols.power (s : Symbols sig) (u v : Term sig) : Term sig :=
  .free s.pow (fun i => if i.val = 0 then u else v)

def Symbols.product (s : Symbols sig) : DHProduct.Ops sig :=
  ⟨s.mul, fun a => .free s.inv (fun _ => a), .free s.one (fun i => Fin.elim0 (s.oneArity ▸ i))⟩

/-- A single positive exponent factor. Its internal syntax and its result
sort are unrestricted by this condition. -/
structure Factor (s : Symbols sig) (t : Term sig) : Prop where
  nonMul : ConstructorVariants.head t ≠ .ac s.mul
  nonInv : ConstructorVariants.head t ≠ .free s.inv
  nonUnit : ConstructorVariants.head t ≠ .free s.one

/-- Substitution can change every parameter beneath a fixed outer symbol.
It cannot turn a positive factor at that head into a DH group operation. -/
theorem Factor.subst {s : Symbols sig} {r : Term sig} (h : Factor s r)
    (fixed : ∀ v, r ≠ .var v) (σ : Substitution sig) : Factor s (σ.apply r) := by
  have same : ConstructorVariants.head (σ.apply r) = ConstructorVariants.head r := by
    cases r with
    | var v => exact False.elim (fixed v rfl)
    | _ => rfl
  exact ⟨fun eq => h.nonMul (same.symm.trans eq),fun eq => h.nonInv (same.symm.trans eq),
    fun eq => h.nonUnit (same.symm.trans eq)⟩

theorem Factor.single {s : Symbols sig} {r : Term sig} (h : Factor s r) :
    Cancellation.flatten s.mul r = [Cancellation.classOf r] := by
  cases r with
  | ac f a b =>
    classical
    have ne : s.mul ≠ f := fun eq => h.nonMul (eq ▸ rfl)
    simp [Cancellation.flatten,ne]
  | _ => rfl

end TamarinAlgebra.Rewriting.DHPeer
