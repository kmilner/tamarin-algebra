-- The library's catalogue. TamarinAlgebra/Contract.lean and TamarinAlgebra/Proposers.lean both
-- import it, so every module listed here, and everything it imports, is built
-- and checked with them; their theorems, and the tests that import this file
-- or TamarinAlgebra.Proposers, can use any of it without importing it. The import
-- graph therefore shows no module as unused: what uses a module has to be read
-- from the compiled declarations (see "Layout" in README.md). Each module is
-- listed under the first of these roles that applies to it.

-- Specification: the modules under TamarinAlgebra/Spec/, which define every
-- constant of SpecManifest.txt apart from the exports and the declaration
-- reader of TamarinAlgebra.Runtime.Wire.Whole. Pinned: changing one of those
-- constants fails the export audit.
import TamarinAlgebra.Spec.Algebra
import TamarinAlgebra.Spec.Models
import TamarinAlgebra.Spec.Substitution
import TamarinAlgebra.Spec.Unification
import TamarinAlgebra.Spec.Matching
import TamarinAlgebra.Spec.Rewriting
import TamarinAlgebra.Spec.Variants
import TamarinAlgebra.Spec.MaudeOperations
import TamarinAlgebra.Spec.VariantCheck
import TamarinAlgebra.Spec.SignatureExtension
import TamarinAlgebra.Spec.SubtermTable
import TamarinAlgebra.Spec.Wire.Dictionary
import TamarinAlgebra.Spec.Wire.Packets
import TamarinAlgebra.Spec.Wire.UnifierNames
import TamarinAlgebra.Spec.Wire.Tables
import TamarinAlgebra.Spec.Wire.Theory
import TamarinAlgebra.Spec.Wire.Matching
import TamarinAlgebra.Spec.Wire.VariantDecision

-- Reference code: modules that define constants of BehaviourManifest.txt, the
-- closures of the two behaviour statements. That is the port of Maude's
-- unifier (MaudeUnify*), the generator of Maude's variant listings
-- (MaudeVariants*, TheoryMaudeVariants) and the library code they run, which
-- includes the total unifier and the variant checker. Frozen like the
-- specification.
import TamarinAlgebra.Match.MatchingFree
import TamarinAlgebra.AC.Homogeneous.ForcedOperandClasses
import TamarinAlgebra.AC.System.ACRowElimination
import TamarinAlgebra.AC.Basis.ACBasis
import TamarinAlgebra.AC.Basis.ACBasisAnswers
import TamarinAlgebra.AC.System.ACReferenceBranch
import TamarinAlgebra.Unify.Mixed.MixedUnification
import TamarinAlgebra.AC.Homogeneous.OperandAbstraction
import TamarinAlgebra.Unify.ResidualSearch
import TamarinAlgebra.AC.System.ACSubproductReduction
import TamarinAlgebra.Rewrite.ContextualReduction
import TamarinAlgebra.Variants.Join.VariantJoinPacked
import TamarinAlgebra.Variants.Narrowing.SymbolicNarrowing
import TamarinAlgebra.Variants.Narrowing.TableNarrowing
import TamarinAlgebra.Maude.Unify.MaudeUnifyDag
import TamarinAlgebra.Maude.Unify.MaudeUnifyDiophantine
import TamarinAlgebra.Maude.Unify.MaudeUnifySelection
import TamarinAlgebra.Maude.Unify.MaudeUnifyFactor
import TamarinAlgebra.Maude.Unify.MaudeUnifyAlgorithm
import TamarinAlgebra.Maude.Unify.MaudeUnifyFinish
import TamarinAlgebra.Maude.Unify.MaudeUnifyWire
import TamarinAlgebra.Maude.Unify.MaudeUnifyExport
import TamarinAlgebra.Maude.Variants.MaudeVariantsTerms
import TamarinAlgebra.Maude.Variants.MaudeVariantsMatch
import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrow
import TamarinAlgebra.Maude.Variants.MaudeVariantsSearch
import TamarinAlgebra.Maude.Variants.MaudeVariantsExport
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariants

-- Runtime code and contract proofs: in the import closure of TamarinAlgebra.Runtime,
-- or needed by a theorem of TamarinAlgebra.Contract.
import TamarinAlgebra.Wire.TermEncoding
import TamarinAlgebra.Match.MatchingConjunction
import TamarinAlgebra.Theory.Xor.BinaryXorClassification
import TamarinAlgebra.Core.AtomicACPair
import TamarinAlgebra.AC.Homogeneous.HomogeneousContract
import TamarinAlgebra.Unify.Answers.CallerFreshening
import TamarinAlgebra.Rewrite.RootExclusion
import TamarinAlgebra.AC.Feasibility.ACFeasibility
import TamarinAlgebra.AC.Feasibility.ACColumnSupport
import TamarinAlgebra.AC.System.ACUnifierExclusion
import TamarinAlgebra.Variants.Narrowing.NarrowingFrontier
import TamarinAlgebra.Theory.DH.DHBase
import TamarinAlgebra.Variants.Join.VariantJoinLeaf
import TamarinAlgebra.Variants.Join.VariantJoinAmbient
import TamarinAlgebra.Variants.Join.VariantJoinSubsumption
import TamarinAlgebra.Theory.Xor.VariantComposition
import TamarinAlgebra.Unify.Answers.UnifierSize
import TamarinAlgebra.Theory.DH.DHSignedMatrix
import TamarinAlgebra.Theory.DH.DHSignedBlocks
import TamarinAlgebra.Theory.DH.DHSignedVariantFamily
import TamarinAlgebra.Theory.DH.DHStaging
import TamarinAlgebra.Theory.Bilinear.BilinearPowerSpine
import TamarinAlgebra.Rewrite.ReduceViaSteps
import TamarinAlgebra.Variants.Narrowing.CompleteNarrowing
import TamarinAlgebra.Maude.Unify.MaudeUnifySemantics
import TamarinAlgebra.Maude.Unify.MaudeUnifySolvedFormProofs
import TamarinAlgebra.Maude.Unify.MaudeUnifySolvedForm
import TamarinAlgebra.Maude.Unify.MaudeUnifyRows
import TamarinAlgebra.Maude.Unify.MaudeUnifyClassify
import TamarinAlgebra.Maude.Unify.MaudeUnifyACStepProofs
import TamarinAlgebra.Maude.Unify.MaudeUnifyACStep
import TamarinAlgebra.Maude.Unify.MaudeUnifyFinishProofs
import TamarinAlgebra.Maude.Unify.MaudeUnifyRun
import TamarinAlgebra.Maude.Unify.MaudeUnifyBridge
import TamarinAlgebra.Unify.Total.UnifyFamilyCheck
import TamarinAlgebra.Unify.Total.UnifyChecked
import TamarinAlgebra.Maude.Variants.MaudeVariantsClosure
import TamarinAlgebra.Maude.Variants.MaudeVariantsSemantics
import TamarinAlgebra.Maude.Variants.MaudeVariantsSearchProofs
import TamarinAlgebra.Maude.Variants.MaudeVariantsNarrowProofs
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsWire

-- The runtime, whose exports the theorems of TamarinAlgebra/Contract.lean state.
import TamarinAlgebra.Runtime

-- Unpinned proofs and library facts: needed by TamarinAlgebra/Proposers.lean
-- (unpinned), by tests, or by both, and by nothing above.
import TamarinAlgebra.Theory.SignatureTable
import TamarinAlgebra.Unify.Answers.FlatAnswerIncidence
import TamarinAlgebra.Theory.Xor.XorVariants
import TamarinAlgebra.Theory.Xor.XorFlatPacked

-- Needed by tests only.
import TamarinAlgebra.Core.Reflexive
import TamarinAlgebra.Maude.MaudeOperationRefinements
import TamarinAlgebra.Rewrite.Tables.ConstructorReduction
-- The model of the request-local interner of tamarin-rs (its lean_identity.rs cites it).
import TamarinAlgebra.Wire.IdentityTable
