import TamarinAlgebra.Wire.CertifiedTableWire
import TamarinAlgebra.Rewrite.Tables.RefutedTable
import TamarinAlgebra.Wire.TheoryWire
import TamarinAlgebra.Wire.CertifiedReductionWire
import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Wire.TotalMatchWire
import TamarinAlgebra.Unify.Total.TotalUnifyExists
import TamarinAlgebra.Unify.Total.TotalUnifyFast
import TamarinAlgebra.Wire.TheoryWireFast
import TamarinAlgebra.Unify.Answers.UnifierNames
import TamarinAlgebra.Unify.Total.PackedConjunction
import TamarinAlgebra.Maude.Unify.MaudeUnifyExport
import TamarinAlgebra.Maude.Unify.MaudeUnifyFast
import TamarinAlgebra.Maude.Unify.MaudeUnifyFactored
import TamarinAlgebra.Unify.Total.UnifyFamilyCheck
import TamarinAlgebra.Unify.Total.UnifyChecked
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariants
import TamarinAlgebra.Maude.Variants.MaudeVariantsFast
import TamarinAlgebra.Runtime.Unify.UnifierSelfNames
-- No export names these, but build.rs links the TamarinAlgebra.Runtime modules that Lake reaches
-- through this library's own imports, and each of these (with what it imports) is otherwise
-- reached only through a module of TamarinAlgebra/ outside Runtime/ in the runtime's import closure:
-- ACForcedCoordinates (with ACSpanCertificate) through TamarinAlgebra.AC.Homogeneous.ForcedOperandClasses,
-- ACFeasibility through TamarinAlgebra.AC.Feasibility.ACFeasibility, SignedGraph through TamarinAlgebra.Theory.DH.DHSignedMatrix and
-- Trees through TamarinAlgebra.Wire.WholeProblem.
import TamarinAlgebra.Runtime.AC.Basis.ACForcedCoordinates
import TamarinAlgebra.Runtime.AC.Feasibility.ACFeasibility
import TamarinAlgebra.Runtime.Theory.DH.SignedGraph
import TamarinAlgebra.Runtime.Wire.Trees

/-!
Fixed native export wrapper. Cargo builds this target without the proof/audit
harness. TamarinAlgebra.Contract separately verifies these exact entry points before merge.
-/
namespace TamarinAlgebra.Executable

@[export tamarin_unpack_conjunction]
def unpackConjunction (nodes : PackedConjunction.Rows) (limit lhs rhs : UInt64) : PackedConjunction.Rows :=
  PackedConjunction.run nodes limit lhs rhs

/-! The searches of an interruptible export under a given caller. The caller
is an explicit argument here and an instance argument below. The compiler
specializes the calls in the body of a function for its instance arguments
only if the function has no instance argument of its own, so these four are
where the searches get specialized for the declarations of a packet. -/

@[noinline] def totalUnifyFor (i : Interrupt) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) : Array (Array UInt64) := @TotalUnifyWire.run i decls nodes roots

@[noinline] def totalUnifyExistsFor (i : Interrupt) (decls : Array UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : UInt8 :=
  @TotalUnifyWire.runExists i decls nodes roots

@[noinline] def maudeUnifyFor (i : Interrupt) (decls : Array UInt64) (ranks : Array (Array UInt64))
    (fuel : UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  @MaudeUnifyExport.runFast i decls ranks fuel nodes roots

@[noinline] def unifyCheckFor (i : Interrupt) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) (family : Array (Array UInt64)) (hints : Array UInt64) : Array (Array UInt64) :=
  @UnifyFamilyCheck.run i decls nodes roots family hints

@[noinline] def pathReduceFor (i : Interrupt) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (root fuel : UInt64) : Array (Array UInt64) :=
  @PathReductionWire.run i ds ns rules root fuel

@[noinline] def sessionReduceFor (i : Interrupt) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (root fuel : UInt64) :
    Array (Array UInt64) :=
  @SessionReductionWire.run i ds ns rules extra root fuel

def totalUnify (poll : Unit → Bool) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => totalUnifyFor i decls nodes roots

def totalUnifyExists (poll : Unit → Bool) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) : UInt8 :=
  Interrupt.run poll 4 fun i => totalUnifyExistsFor i decls nodes roots

def maudeUnify (poll : Unit → Bool) (decls : Array UInt64) (ranks : Array (Array UInt64)) (fuel : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => maudeUnifyFor i decls ranks fuel nodes roots

@[noinline] def factoredUnifyFor (i : Interrupt) (decls : Array UInt64) (ranks : Array (Array UInt64))
    (fuel : UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  @FactoredMaudeUnify.run i decls ranks fuel nodes roots

def factoredUnify (poll : Unit → Bool) (decls : Array UInt64) (ranks : Array (Array UInt64)) (fuel : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => factoredUnifyFor i decls ranks fuel nodes roots

def unifyCheck (poll : Unit → Bool) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) (family : Array (Array UInt64)) (hints : Array UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => unifyCheckFor i decls nodes roots family hints

@[noinline] def unifyCheckedFor (i : Interrupt) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) (family : Array (Array UInt64)) : Array (Array UInt64) :=
  @UnifyChecked.run i decls nodes roots family

def unifyChecked (poll : Unit → Bool) (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) (family : Array (Array UInt64)) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4], #[4]] fun i => unifyCheckedFor i decls nodes roots family

/-- Tables that name the variables a family of unifiers adds to its query:
see `TamarinAlgebra.UnifierNames`. -/
@[export tamarin_name_unifiers]
def nameUnifiers (names heads : Array UInt64) (ranges proposal : Array (Array UInt64))
    (nat low : Bool) : Array (Array UInt64) :=
  UnifierNames.run names heads ranges proposal nat low

/-- A proposal for `nameUnifiers`, made from what the caller reads off the
reply of the unifier: see `TamarinAlgebra.UnifierSelfNames`. Nothing is promised about
it; `nameUnifiers` tests it as any other proposal. -/
@[export tamarin_propose_unifier_names]
def proposeUnifierNames (names heads order : Array UInt64) (ranges : Array (Array UInt64))
    (singles counts : Array UInt64) : Array (Array UInt64) :=
  UnifierSelfNames.propose names heads order ranges singles counts

/-- The reading of a reply of the unifier through the tables of
`nameUnifiers`, as the caller's reader has to produce it. The caller's tests
compare the two. `#[#[0]]` when there is no reading. -/
@[export tamarin_apply_names]
def applyNames (tables : Array (Array UInt64)) (nat : Bool) (reply : Array (Array UInt64)) :
    Array (Array UInt64) :=
  (UnifierNames.apply tables nat reply).getD #[#[0]]

def totalMatch (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots ids : Array UInt64) :
    Array (Array UInt64) := TotalMatchWire.run decls nodes roots ids

def totalMatchExists (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots ids : Array UInt64) :
    UInt8 := TotalMatchWire.runExists decls nodes roots ids

def pathReduce (poll : Unit → Bool) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (root fuel : UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => pathReduceFor i ds ns rules root fuel

def sessionReduce (poll : Unit → Bool) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (root fuel : UInt64) :
    Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => sessionReduceFor i ds ns rules extra root fuel

@[noinline] def sessionVariantCheckFor (i : Interrupt) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (family : Array (Array UInt64)) (fuel work : UInt64) : Array (Array UInt64) :=
  @SessionVariantCheckWire.run i ds ns rules extra roots family fuel work

def sessionVariantCheck (poll : Unit → Bool) (ds : Array UInt64) (ns : Array (Array UInt64))
    (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (family : Array (Array UInt64)) (fuel work : UInt64) : Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => sessionVariantCheckFor i ds ns rules extra roots family fuel work

def certifyTable (ds : Array UInt64) (ns : Array (Array UInt64)) (rules : Array UInt64) (fuel : UInt64) : CertifyVerdict :=
  CertifiedTableWire.run ds ns rules fuel

def refuteTable (ds : Array UInt64) (ns : Array (Array UInt64)) (rules : Array UInt64) (fuel : UInt64) : Bool :=
  RefutedTable.run ds ns rules fuel

/-! Exports over the theory of a Tamarin file (`TamarinAlgebra.Theory`): the caller
sends the builtin flags, the arities of its other free symbols and the number
of its AC symbols instead of declaration words, and the user rules of a table.
The builtin rules are added here. Each export is the export above on the packet
`TamarinAlgebra.Theory` builds; arguments that are not those of a valid signature get
the reply to an undecodable packet. The terms of a call on a table arrive as
rows `extra` numbered from 0, and `root`, `roots` and `family` index them. -/

@[export tamarin_theory_unify]
def theoryUnify (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : Array (Array UInt64) :=
  totalUnify poll (Theory.wireDeclarations flags free ac) nodes roots

/-- The port of Maude's unification algorithm on the query of `theoryUnify`,
under the caller's ranks and fuel: see `TamarinAlgebra.MaudeUnifyExport`. -/
@[export tamarin_theory_maude_unify]
def theoryMaudeUnify (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (ranks : Array (Array UInt64)) (fuel : UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    Array (Array UInt64) :=
  maudeUnify poll (Theory.wireDeclarations flags free ac) ranks fuel nodes roots

/-- The Maude backend's free unifier, then the port of Maude's unification
algorithm on the equations it leaves, the port's answers composed with the free
unifier's bindings: a reply of the shape of `theoryUnify`'s, under the caller's
ranks and fuel. See `TamarinAlgebra.FactoredMaudeUnify`. -/
@[export tamarin_theory_factored_unify]
def theoryFactoredUnify (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (ranks : Array (Array UInt64)) (fuel : UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    Array (Array UInt64) :=
  factoredUnify poll (Theory.wireDeclarations flags free ac) ranks fuel nodes roots

/-- Whether a proposed family of unifiers of the query of `theoryUnify`, written
as the rows of a reply of `theoryMaudeUnify` after its status row, is a
complete set of unifiers: see `TamarinAlgebra.UnifyFamilyCheck`. The hints order the
search only. -/
@[export tamarin_theory_unify_check]
def theoryUnifyCheck (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) (family : Array (Array UInt64))
    (hints : Array UInt64) : Array (Array UInt64) :=
  unifyCheck poll (Theory.wireDeclarations flags free ac) nodes roots family hints

/-- The reply of `theoryUnifyCheck` on the family, with hints of its own,
followed by the reply of `theoryUnify`, from one run of the total unifier: see
`TamarinAlgebra.UnifyChecked`. -/
@[export tamarin_theory_unify_checked]
def theoryUnifyChecked (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) (family : Array (Array UInt64)) :
    Array (Array UInt64) :=
  unifyChecked poll (Theory.wireDeclarations flags free ac) nodes roots family

@[export tamarin_theory_unify_exists]
def theoryUnifyExists (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (roots : Array UInt64) : UInt8 :=
  totalUnifyExists poll (Theory.wireDeclarations flags free ac) nodes roots

@[export tamarin_theory_match]
def theoryMatch (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64))
    (roots ids : Array UInt64) : Array (Array UInt64) :=
  totalMatch (Theory.wireDeclarations flags free ac) nodes roots ids

@[export tamarin_theory_match_exists]
def theoryMatchExists (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (roots ids : Array UInt64) : UInt8 :=
  totalMatchExists (Theory.wireDeclarations flags free ac) nodes roots ids

/-- The certifier's `CertifyVerdict` on the table of the theory, its builtin
rules and the user rules, with the budget `fuel`. In C it is the index of the
constructor: 0 `rejected`, 1 `accepted`, 2 `outOfBudget`. -/
@[export tamarin_theory_certify]
def theoryCertify (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64))
    (rules : Array UInt64) (fuel : UInt64) : CertifyVerdict :=
  let p := Theory.wirePacket flags free ac nodes rules
  certifyTable p.ds p.ns p.es fuel

/-- `true` proves that the table of the theory, builtin rules and user rules,
is not a canonical presentation: a left side of one of its rules has two
irreducible reducts that differ modulo the declared C and AC laws (see
`TamarinAlgebra.RefutedTable`). `fuel` bounds the rewrite tree explored from each
left side; `false` carries no information. -/
@[export tamarin_theory_refute]
def theoryRefute (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64))
    (rules : Array UInt64) (fuel : UInt64) : Bool :=
  let p := Theory.wirePacket flags free ac nodes rules
  refuteTable p.ds p.ns p.es fuel

@[export tamarin_theory_path_reduce]
def theoryPathReduce (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64))
    (root fuel : UInt64) : Array (Array UInt64) :=
  let p := Theory.wirePacket flags free ac nodes rules
  let ds := if rules.all (fun i => i.toNat < nodes.size) then p.ds else Theory.undecodable
  pathReduce poll ds (p.ns ++ Theory.moveRows p.ns.size extra) p.es
    (Theory.place p.ns.size extra.size root) fuel

@[export tamarin_theory_reduce]
def theoryReduce (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64))
    (root fuel : UInt64) : Array (Array UInt64) :=
  let p := Theory.wirePacket flags free ac nodes rules
  sessionReduce poll p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
    (Theory.place p.ns.size extra.size root) fuel

@[export tamarin_theory_variant_check]
def theoryVariantCheck (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64))
    (roots : Array UInt64) (family : Array (Array UInt64)) (fuel work : UInt64) :
    Array (Array UInt64) :=
  let p := Theory.wirePacket flags free ac nodes rules
  sessionVariantCheck poll p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
    (roots.map (Theory.place p.ns.size extra.size))
    (family.map (·.map (Theory.place p.ns.size extra.size))) fuel work

@[noinline] def theoryMaudeVariantsFor (i : Interrupt) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (ranks : Array (Array UInt64)) (fuel : UInt64) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Array (Array UInt64) :=
  @TheoryMaudeVariants.run i flags free ac nodes rules extra roots ranks fuel module sides

/-- Maude's variants of the observations of `theoryVariantCheck`, under the
caller's ranks and fuel and with the equations of the Maude module, written as
the family of a call of `theoryVariantCheck`: see `TamarinAlgebra.TheoryMaudeVariants`. -/
@[export tamarin_theory_maude_variants]
def theoryMaudeVariants (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (ranks : Array (Array UInt64)) (fuel : UInt64) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => theoryMaudeVariantsFor i flags free ac nodes rules extra roots ranks fuel
    module sides

end TamarinAlgebra.Executable
