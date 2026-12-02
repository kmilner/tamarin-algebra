import Std.Data.HashMap.Lemmas
import TamarinRuntime
import Tamarin.FactoredAC

namespace Tamarin.FactoredUnificationTests
open FactoredUnification

private def x : Variable := ⟨0, .msg⟩
private def y : Variable := ⟨1, .msg⟩
private def z : Variable := ⟨2, .msg⟩

variable {sig : Signature}

private def residual : Problem sig := [⟨.var z, .var z⟩]
private def original : Problem sig := ⟨.var x, .var y⟩ :: residual
private def factor : Substitution sig := .binding x (.var y) (.var y)
private def arm : Substitution sig := .binding z (.var y) (.var y)

private theorem trace : Trace (original (sig := sig)) .identity residual factor :=
  .bind x (.var y) (.var y) (by change x ≠ y; decide) residual .identity

private theorem observes (v : Variable) : (residual (sig := sig)).Occurs v ↔ v = z := by
  simp [residual, Problem.Occurs, Term.Occurs]

/-- z ↦ y represents every solution of z = z when y is available as a witness. -/
private theorem residual_correct : (Outcome.complete [arm (sig := sig)]).CorrectIn residual [] := by
  constructor
  · constructor
    · intro σ _ e he
      obtain rfl : e = ⟨.var z, .var z⟩ := List.mem_singleton.mp he
      exact .refl _
    · intro ρ _
      refine ⟨arm, List.mem_singleton_self _, Substitution.binding y (ρ.image z) (ρ.sorted z), ?_⟩
      intro v hv
      obtain rfl := (observes v).mp hv
      exact .refl _
  · intro σ hσ v hv
    obtain rfl : σ = arm := List.mem_singleton.mp hσ
    exact Substitution.binding_image_other _ _ _ _ (fun hz => hv ((observes v).mpr hz))
  · intro _ _ _ _ _ _ _ hin
    exact List.not_mem_nil hin

/-- The factor retains y after y has disappeared from the residual. If the
residual picks y as its witness for z, the only composed arm forces y = z.
The original solution x ↦ y leaves z independent. -/
example : Factoring (original (sig := sig)) residual factor ∧
    Scope (original (sig := sig)).Occurs residual (factor (sig := sig)) ∧
    (Outcome.complete [arm (sig := sig)]).CorrectIn residual [] ∧
    ¬ Protected original residual (factor (sig := sig)) [] ∧
    ¬ Covers original [arm.compose (factor (sig := sig))] := by
  refine ⟨trace.factoring, trace.original_scope, residual_correct, ?_, ?_⟩
  · intro protectedVars
    have := protectedVars x ⟨_, List.mem_cons_self, Or.inl rfl⟩ y rfl
      (fun h => (by decide : y ≠ z) ((observes y).mp h))
    exact List.not_mem_nil this
  · intro covers
    have solves : original.Solves (factor (sig := sig)) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact .refl _
      · obtain rfl : e = ⟨.var z, .var z⟩ := List.mem_singleton.mp he
        exact .refl _
    obtain ⟨σ, hσ, δ, agrees⟩ := covers factor solves
    obtain rfl : σ = arm.compose factor := List.mem_singleton.mp hσ
    have hy : EquivB (.var y) (δ.image y) :=
      agrees y ⟨_, List.mem_cons_self, Or.inr rfl⟩
    have hz : EquivB (.var z) (δ.image y) :=
      agrees z ⟨⟨.var z, .var z⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), Or.inl rfl⟩
    exact (by decide : y ≠ z) (((hy.trans hz.symm).occurs_iff y).mp rfl)

namespace Production
open ACSystem Homogeneous Whole WholeProblem FactoredAC

-- x = y and 2x = 3z. Factoring changes a variable occurring twice in the
-- matrix. The wire shares the flat triple z + z + z across both systems.
private def signature : Signature where
  FreeSym := Empty
  CSym := Empty
  ACSym := Unit
  Atom := Empty
  arity := Empty.elim
  inputSort := fun f => nomatch f
  outputSort := Empty.elim
  cSort := Empty.elim
  acSort := fun _ => .msg
  atomSort := Empty.elim

private def plus : signature.ACSym := ()
private def rows : List ACSystem.Row := [⟨⟨y,[y]⟩, ⟨z,[z,z]⟩⟩]
private def request : Request signature :=
  ⟨⟨.var x, .var y⟩ :: problem plus [⟨⟨x,[x]⟩, ⟨z,[z,z]⟩⟩], [⟨100,.msg⟩]⟩

private def unusedNames : Names Empty := ⟨Empty.elim, fun _ => none⟩
private def codec : Codec signature where
  vars := ⟨fun v => if v = y then 0 else if v = z then 1 else 2,
    fun i => if i = 0 then some y else if i = 1 then some z else if i = 2 then some x else none⟩
  atoms := unusedNames
  frees := unusedNames
  comms := unusedNames
  acs := ⟨fun _ => 7, fun i => if i = 7 then some () else none⟩

private def packet : Input signature where
  codec := codec
  decls := #[4,7,2,2,2,2]
  nodes := #[#[0,2,2], #[0,0,2], #[0,1,2], #[4,7,0,0], #[4,7,1,1], #[4,7,2,2,2]]
  original := #[0,1,3,5]
  bindings := #[0,1]
  residual := #[4,5]

private theorem wire : packet.Represents request.problem factor (problem plus rows) := by
  intro ds ts os bs rs hd ht ho hb hr
  have decoded : declarations packet.decls.toList = some [⟨4,7,2,[2,2]⟩] := by
    change declarations [4,7,2,2,2,2] = _
    simp [declarations, guard]
  rw [decoded] at hd
  cases hd
  let xr := encode codec (Term.var x)
  let yr := encode codec (Term.var y)
  let zr := encode codec (Term.var z)
  let twice (t : Tree) := Tree.app 4 7 [t,t]
  let three := Tree.app 4 7 [zr,zr,zr]
  let trees := #[xr,yr,zr,twice xr,twice yr,three]
  have nodes : decodeNodes [⟨4,7,2,[2,2]⟩] packet.nodes = some trees := by
    apply beq_iff_eq.mp
    dsimp only [trees, xr,yr,zr, twice, three]
    decide +kernel
  rw [nodes] at ht
  replace ht := Option.some.inj ht
  subst ts
  have src : readEquations trees packet.original.toList = some [(xr,yr),(twice xr,three)] := by rfl
  have sub : readEquations trees packet.bindings.toList = some [(xr,yr)] := by rfl
  have dst : readEquations trees packet.residual.toList = some [(twice yr,three)] := by rfl
  rw [src] at ho
  rw [sub] at hb
  rw [dst] at hr
  replace ho := Option.some.inj ho
  replace hb := Option.some.inj hb
  replace hr := Option.some.inj hr
  subst os bs rs
  have flat := Layout.flatten 7 [zr] [zr,zr] []
  refine ⟨⟨.cons (.refl _) (.refl _) (.cons (.refl _) flat .nil), ?_⟩,
    ⟨.cons (.refl _) flat .nil, ?_⟩, [x], ⟨.refl _, ?_⟩, factor.outside⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩

private def frame : Frame plus rows 2 where
  names := fun i => if i = 0 then y else z
  index := fun v => if v = y then some 0 else if v = z then some 1 else none
  inverse := by decide
  live := by
    intro v hv
    have h : v = y ∨ v = z := by simpa [rows, variables, Side.vars] using hv
    rcases h with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  used := by decide
  sorts := by decide

private def answer : Answers := #[#[#[0,0,0], #[0,0]]]
private def witness (_ : UInt64) : Variable := ⟨3,.msg⟩

-- The two exports return a nonempty arm whose five entries all denote one
-- witness. Only slot zero is used, so a locally constant slot map suffices.
private def projected : Answers := #[#[#[0,0,0,0], #[1,0,0]]]

private def three := (Side.mk (witness 0) [witness 0, witness 0]).term plus
private def two := (Side.mk (witness 0) [witness 0]).term plus
end Production
end Tamarin.FactoredUnificationTests
