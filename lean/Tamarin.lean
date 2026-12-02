-- The library's catalogue. TamarinCI.lean and TamarinProposers.lean both
-- import it, so every module listed here, and everything it imports, is built
-- and checked with them; their theorems, and the tests that import this file
-- or TamarinProposers, can use any of it without importing it. The import
-- graph therefore shows no module as unused: what uses a module has to be read
-- from the compiled declarations (see "Layout" in README.md). Each module is
-- listed under the first of these roles that applies to it.

-- Specification: modules that define constants of SpecManifest.txt (the
-- algebra, substitutions, unification, models). Pinned: changing one of those
-- constants fails the export audit.
import Tamarin.Core.Algebra
import Tamarin.Core.Substitution
import Tamarin.Core.Unification
import Tamarin.Core.Models
import Tamarin.Core.GroundTerms
import Tamarin.Core.FreshSubstitution
import Tamarin.Core.ACRepresentation
import Tamarin.Core.GroundACEquality

-- Reference code: modules that define constants of BehaviourManifest.txt, the
-- closures of the two behaviour statements. That is the port of Maude's
-- unifier (MaudeUnify*), the generator of Maude's variant listings
-- (MaudeVariants*, TheoryMaudeVariants) and the library code they run, which
-- includes the total unifier and the variant checker. Frozen like the
-- specification.
import Tamarin.Match.MatchingFree
import Tamarin.AC.Homogeneous.ForcedOperandClasses
import Tamarin.AC.System.ACRowElimination
import Tamarin.AC.Basis.ACBasis
import Tamarin.AC.Basis.ACBasisAnswers
import Tamarin.AC.System.ACReferenceBranch
import Tamarin.Unify.Mixed.MixedUnification
import Tamarin.AC.Homogeneous.OperandAbstraction
import Tamarin.Unify.ResidualSearch
import Tamarin.AC.System.ACSubproductReduction
import Tamarin.Rewrite.ContextualReduction
import Tamarin.Variants.Join.VariantJoinPacked
import Tamarin.Variants.Narrowing.SymbolicNarrowing
import Tamarin.Variants.Narrowing.TableNarrowing
import Tamarin.Maude.Unify.MaudeUnifyDag
import Tamarin.Maude.Unify.MaudeUnifyDiophantine
import Tamarin.Maude.Unify.MaudeUnifySelection
import Tamarin.Maude.Unify.MaudeUnifyFactor
import Tamarin.Maude.Unify.MaudeUnifyAlgorithm
import Tamarin.Maude.Unify.MaudeUnifyFinish
import Tamarin.Maude.Unify.MaudeUnifyWire
import Tamarin.Maude.Unify.MaudeUnifyExport
import Tamarin.Maude.Variants.MaudeVariantsTerms
import Tamarin.Maude.Variants.MaudeVariantsMatch
import Tamarin.Maude.Variants.MaudeVariantsNarrow
import Tamarin.Maude.Variants.MaudeVariantsSearch
import Tamarin.Maude.Variants.MaudeVariantsExport
import Tamarin.Maude.TheoryVariants.TheoryMaudeVariants

-- Runtime code and contract proofs: in the import closure of TamarinRuntime,
-- or needed by a theorem of TamarinCI.
import Tamarin.Wire.TermEncoding
import Tamarin.Match.MatchingConjunction
import Tamarin.Theory.Xor.BinaryXorClassification
import Tamarin.Core.AtomicACPair
import Tamarin.AC.Homogeneous.HomogeneousContract
import Tamarin.Unify.Answers.CallerFreshening
import Tamarin.Rewrite.RootExclusion
import Tamarin.AC.Feasibility.ACFeasibility
import Tamarin.AC.Feasibility.ACColumnSupport
import Tamarin.AC.System.ACUnifierExclusion
import Tamarin.Variants.Narrowing.NarrowingFrontier
import Tamarin.Theory.DH.DHBase
import Tamarin.Variants.Join.VariantJoinLeaf
import Tamarin.Variants.Join.VariantJoinAmbient
import Tamarin.Variants.Join.VariantJoinSubsumption
import Tamarin.Theory.Xor.VariantComposition
import Tamarin.Unify.Answers.UnifierSize
import Tamarin.Theory.DH.DHSignedMatrix
import Tamarin.Theory.DH.DHSignedBlocks
import Tamarin.Theory.DH.DHSignedVariantFamily
import Tamarin.Theory.DH.DHStaging
import Tamarin.Theory.Bilinear.BilinearPowerSpine
import Tamarin.Rewrite.ReduceViaSteps
import Tamarin.Variants.Narrowing.CompleteNarrowing
import Tamarin.Maude.Unify.MaudeUnifySemantics
import Tamarin.Maude.Unify.MaudeUnifySolvedFormProofs
import Tamarin.Maude.Unify.MaudeUnifySolvedForm
import Tamarin.Maude.Unify.MaudeUnifyRows
import Tamarin.Maude.Unify.MaudeUnifyClassify
import Tamarin.Maude.Unify.MaudeUnifyACStepProofs
import Tamarin.Maude.Unify.MaudeUnifyACStep
import Tamarin.Maude.Unify.MaudeUnifyFinishProofs
import Tamarin.Maude.Unify.MaudeUnifyRun
import Tamarin.Maude.Unify.MaudeUnifyBridge
import Tamarin.Unify.Total.UnifyFamilyCheck
import Tamarin.Unify.Total.UnifyChecked
import Tamarin.Maude.Variants.MaudeVariantsClosure
import Tamarin.Maude.Variants.MaudeVariantsSemantics
import Tamarin.Maude.Variants.MaudeVariantsSearchProofs
import Tamarin.Maude.Variants.MaudeVariantsNarrowProofs
import Tamarin.Maude.TheoryVariants.TheoryMaudeVariantsWire

-- The runtime, whose exports the theorems of TamarinCI.lean state.
import TamarinRuntime

-- Unpinned proofs and library facts: needed by TamarinProposers.lean
-- (unpinned), by tests, or by both, and by nothing above.
import Tamarin.Theory.SignatureTable
import Tamarin.Unify.Answers.FlatAnswerIncidence
import Tamarin.Theory.Xor.XorVariants
import Tamarin.Theory.Xor.XorFlatPacked

-- Needed by tests only.
import Tamarin.Core.Reflexive
import Tamarin.Maude.MaudeOperationRefinements
import Tamarin.Rewrite.Tables.ConstructorReduction
-- The model of the request-local interner of tamarin-rs (its lean_identity.rs cites it).
import Tamarin.Wire.IdentityTable
