import TamarinAlgebra.Api

/- Run from lean/ with lake env lean ../audit/Coverage.lean.
   Multiset union with no unit. Query x + y = z + a. -/
open TamarinAlgebra
namespace Audit.Coverage
def nodes : Array (Array UInt64) :=
  #[#[0,0,2], #[0,1,2], #[0,2,2], #[1,0,0], #[4,2,0,1], #[4,2,2,3]]
def family := (Executable.theoryUnify (fun _ => false) 8 #[] 0 nodes #[4,5]).extract 1
def extra : Array (Array UInt64) := #[#[], #[0,2,1,0,0], #[1,2,1,0,0], #[2,2,1,0,0]]
def check (rows : Array (Array UInt64)) :=
  Executable.theoryUnifyCheck (fun _ => false) 8 #[] 0 nodes #[4,5] rows #[]
#guard check family == #[#[1]]
#guard check (family ++ extra) == #[#[1]]
-- (a,a,a) is an instance of (t,a,t). The converse fails.
#guard Executable.theoryMatchExists 8 #[] 0 (nodes.push #[0,3,2]) #[6,3,3,3,6,3] #[3] == 1
#guard Executable.theoryMatchExists 8 #[] 0 (nodes.push #[0,3,2]) #[3,6,3,3,3,6] #[] == 2
-- Even retaining both orientations of the split solution loses coverage.
#guard check (family.extract 4 8 ++ family.extract 12 16 ++ extra) == #[#[2,4,0]]
end Audit.Coverage
