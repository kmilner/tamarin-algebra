import TamarinAlgebra.Rewrite.Tables.CertifiedTable
import TamarinAlgebra.Wire.CertifiedTableWire
import TamarinAlgebra.Wire.Fixtures.DHConstructorWireData
import TamarinAlgebra.Wire.Fixtures.DHWireData
import TamarinAlgebra.Wire.Fixtures.XorConstructorWireData
import TamarinAlgebra.Wire.Fixtures.JointGroupWireData
import TamarinAlgebra.Wire.Fixtures.BilinearWireData
import TamarinAlgebra.Wire.TheoryWire

namespace TamarinAlgebra.CertifiedTableTests
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

-- The rule tables of two real Rust packets, decoded as the encoder sent them.
private def dhPacket := (TableWire.input DHWire.declarations DHWire.nodes DHWire.ruleRoots
    DHWire.observationRoots).get (by decide +kernel)
private abbrev dhRules := dhPacket.2.1
private def dhConstructorPacket := (TableWire.input DHConstructorWire.declarations
    DHConstructorWire.nodes DHConstructorWire.ruleRoots DHConstructorWire.observationRoots).get
    (by decide +kernel)
private abbrev dhConstructorRules := dhConstructorPacket.2.1

-- Reconstruct the operator assignment from both real Rust tables.
example : CertifiedTable.admits dhRules 0 := by decide +kernel
example : CertifiedTable.admits dhConstructorRules 0 := by decide +kernel

-- The five declarations are deliberately reordered, with new numeric IDs.
-- Rule variable IDs change too, and equation order has no semantic meaning.
private def relocated : Array UInt64 := #[4,14,2,2,2,2, 2,13,0,2, 2,12,0,2, 2,11,1,2,2, 2,10,2,2,2,2]
private def nodes := DHWire.nodes.map fun row =>
  if row[0]! == 0 then row.set! 1 (row[1]! + 51) else row.set! 1 (row[1]! + 10)

private def check (roots : Array UInt64) := Id.run do
  let some ⟨_,rs,_⟩ := TableWire.input relocated nodes roots #[] | return false
  return CertifiedTable.admits rs.reverse 0

#guard check DHWire.ruleRoots
-- Shape detection still sees all four hints after adding a competing DH rule.
-- Dropping one of the thirteen rules also rejects the module.
#guard !check (DHWire.ruleRoots ++ #[8,5])
#guard (List.range dhRules.length).all fun i =>
  !CertifiedTable.admits (dhRules.eraseIdx i) 1

-- Preserving operator vocabulary and row count alone cannot certify a
-- presentation. Reverse each oriented equation in turn.
#guard (List.range dhRules.length).all fun i =>
  !CertifiedTable.admits (dhRules.modify i (fun r => ⟨r.rhs,r.lhs⟩)) 1

-- The encoder puts the three XOR equations last in the mixed six-rule packet.
-- A missing or reversed equation must never select the full XOR presentation.
private def xorPacket := (TableWire.input XorConstructorWire.declarations XorConstructorWire.nodes
    XorConstructorWire.ruleRoots #[]).get (by decide +kernel)
private abbrev xorRules := xorPacket.2.1

#guard xorRules.length == 6
#guard CertifiedTable.admits xorRules.reverse 0
#guard (List.range 3).all fun offset => !CertifiedTable.admits (xorRules.eraseIdx (offset + 3)) 4
#guard (List.range 3).all fun offset =>
  !CertifiedTable.admits (xorRules.modify (offset + 3) fun r => ⟨r.rhs,r.lhs⟩) 4

-- This extra row keeps every original equation, but makes m ⊕ m return m too.
#guard CertifiedTableWire.run XorConstructorWire.declarations XorConstructorWire.nodes
  (XorConstructorWire.ruleRoots ++ #[9,0]) 4 == .rejected

private def jointPacket := (TableWire.input JointGroupWire.declarations JointGroupWire.nodes
    JointGroupWire.ruleRoots #[]).get (by decide +kernel)
private abbrev jointRules := jointPacket.2.1

-- On this production packet only fst and snd (positions 3 and 7) are optional.
-- Every one of the 16 group rows must have its original orientation.
#guard jointRules.length == 18
#guard CertifiedTable.admits ((jointRules.eraseIdx 7).eraseIdx 3).reverse 0
#guard (List.range 18).all fun i => i == 3 || i == 7 ||
  (!CertifiedTable.admits (jointRules.eraseIdx i) 0 &&
   !CertifiedTable.admits (jointRules.modify i fun r => ⟨r.rhs,r.lhs⟩) 0)

-- Relabeling every XOR application with the DH product's ID makes the two
-- rule sets compete for the same redex, even though all rows are still present.
#guard CertifiedTableWire.run JointGroupWire.declarations
  (JointGroupWire.nodes.map fun row => if row[0]! == 4 && row[1]! == 8 then row.set! 1 4 else row)
  JointGroupWire.ruleRoots 4 == .rejected

private def bpPacket := (TableWire.input BilinearWire.declarations BilinearWire.nodes
    BilinearWire.ruleRoots #[]).get (by decide +kernel)
private abbrev bpRules := bpPacket.2.1

-- These positions in the Rust packet are the nested action, unit action and
-- extraction rows. All three are required even when both group inventories pass.
#guard bpRules.length == 21
#guard ([7,8,20] : List Nat).all fun i => !CertifiedTable.admits (bpRules.eraseIdx i) 0 &&
  !CertifiedTable.admits (bpRules.modify i fun r => ⟨r.rhs,r.lhs⟩) 0
-- A second extract result discards its scalar. Each component must see this
-- competing row in the complete table.
#guard CertifiedTableWire.run BilinearWire.declarations BilinearWire.nodes
  (BilinearWire.ruleRoots ++ #[42,43]) 0 == .rejected
-- Keep the two bilinear heads and remove the three XOR rows; reordering the
-- resulting DH, bilinear, and pairing table also preserves admission.
#guard CertifiedTable.admits (((bpRules.eraseIdx 19).eraseIdx 18).eraseIdx 17).reverse 0

-- A second commutative map shares the point action but has its own extraction
-- equation. Recognition uses the equation shapes without a builtin symbol ID.
private def twoMaps := BilinearWire.declarations ++ #[3,12,2,2,2,2]
private def moreNodes := BilinearWire.nodes ++ #[#[3,12,0,41],#[3,12,0,3],#[2,0,46,1]]
#guard CertifiedTableWire.run twoMaps moreNodes (BilinearWire.ruleRoots ++ #[45,47]) 0 == .accepted
-- Returning a power of the first map changes the second map's law.
#guard CertifiedTableWire.run twoMaps moreNodes (BilinearWire.ruleRoots ++ #[45,44]) 0 != .accepted

-- decode/1, box/1, ok/1, select/2 [C], pair/2, unordered/2 [C], bag/2 [AC].
private def constructorDecls : Array UInt64 := #[
  2,0,1,2,2, 2,1,1,2,2, 2,2,1,2,2, 3,3,2,2,2,2, 2,4,2,2,2,2, 3,5,2,2,2,2, 4,6,2,2,2,2]
private def constructorNodes : Array (Array UInt64) := #[
  #[0,0,2], #[0,1,2], #[2,1,0], #[2,0,2], #[2,2,0], #[3,3,0,1], #[2,4,0,1],
  #[3,5,0,1], #[4,6,0,1], #[3,3,0,0], #[2,2,1], #[2,4,1,0], #[2,1,7], #[2,1,6]]
-- A constructor result is checked against every overlap of the left sides,
-- whose unification spends work: these tables need a budget above zero.
private def admitsResult (roots : Array UInt64) :=
  CertifiedTableWire.run constructorDecls constructorNodes roots 1 == .accepted

-- Every conforming replacement must handle decode(box(x)) -> ok(x).
example {check} (contract : CertifiedTableWire.Correct check) :
    check constructorDecls constructorNodes #[3,4] 1 = .accepted :=
  contract.admits (by decide +kernel)

-- select(x,y) admits exactly the displayed results invariant under x/y exchange.
-- Nested free constructors can wrap either a commutative result or an ordered one.
#guard ([0,1,4,6,10,11,13] : List UInt64).all fun rhs => !admitsResult #[5,rhs]
#guard ([7,8,12] : List UInt64).all fun rhs => admitsResult #[5,rhs]
-- A repeated variable removes the orientation ambiguity. A fresh, unbound output
-- variable would still invalidate the packet's range restriction.
#guard admitsResult #[9,4]
#guard !admitsResult #[9,10]

-- The trapdoor commitment of regression/diff/issue223, as the Rust prover sends
-- it with pairing as user rules: commit/3, open/3, fake/4, pk/1 and
--   commit(n2, fake(n1, r, sk, n2), pk(sk)) = commit(n1, r, pk(sk)),
--   fake(n2, fake(n1, r, sk, n2), sk, n3) = fake(n1, r, sk, n3),
--   open(commit(n, r, pk(sk)), r, sk) = n,
--   open(commit(n1, r, pk(sk)), fake(n1, r, sk, n2), sk) = n2.
-- The left sides nest defined symbols, so the frontier of each left side has
-- to close; it does once the search drops narrowing successors whose inputs
-- are reducible and the pairwise check no longer charges syntactic variables.
private def trapdoor (fuel : UInt64) :=
  let p := Theory.wirePacket 0 #[3,4,1,3,2,1,1] 0
    #[#[0,0,2], #[0,1,2], #[0,2,2], #[0,3,2], #[2,17,1,2,3,0], #[2,21,3], #[2,16,0,4,5],
      #[2,16,1,2,5], #[0,4,2], #[2,17,0,4,3,8], #[2,17,1,2,3,8], #[0,5,2], #[0,6,2],
      #[2,20,11,12], #[2,18,13], #[0,7,2], #[2,16,15,2,5], #[2,19,16,2,3], #[2,19,7,4,3],
      #[2,22,13]]
    #[6,7, 9,10, 14,11, 17,15, 18,0, 19,12]
  CertifiedTableWire.run p.ds p.ns p.es fuel
-- The row check runs out of the work of the budgets 4 and 16, so the
-- certifier asks for more (`outOfBudget`) rather than rejecting.
#guard trapdoor 64 == .accepted
#guard trapdoor 4 == .outOfBudget
#guard trapdoor 16 == .outOfBudget

-- unionUD(add(x, y)) = x with add AC, beside pairing: unionUD(a + b) has the
-- two normal forms a and b, so no depth certifies the table. From a budget of
-- 1 the row check ends with `false`, a rejection no budget changes; with no
-- budget it has no work to spend.
private def unionUD (fuel : UInt64) :=
  let p := Theory.wirePacket 0 #[1,2,1,1] 1
    #[#[0,0,2], #[0,1,2], #[2,17,0,1], #[2,16,2], #[2,18,2], #[0,2,2], #[0,3,2], #[4,16,5,6],
      #[2,19,7]]
    #[3,0, 4,1, 8,5]
  CertifiedTableWire.run p.ds p.ns p.es fuel
#guard ([1,4,64,1024] : List UInt64).all fun fuel => unionUD fuel == .rejected
#guard unionUD 0 == .outOfBudget

end TamarinAlgebra.CertifiedTableTests
