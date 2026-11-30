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
import Tamarin.Algebra
import Tamarin.Substitution
import Tamarin.Unification
import Tamarin.Models
import Tamarin.GroundConjunction
import Tamarin.FreshSubstitution
import Tamarin.ACRepresentation
import Tamarin.GroundACEquality

-- Reference code: modules that define constants of BehaviourManifest.txt, the
-- closures of the two behaviour statements. That is the port of Maude's
-- unifier (MaudeUnify*), the generator of Maude's variant listings
-- (MaudeVariants*, TheoryMaudeVariants) and the library code they run, which
-- includes the total unifier and the variant checker. Frozen like the
-- specification.
import Tamarin.MatchingFree
import Tamarin.ForcedOperandClasses
import Tamarin.ACRowElimination
import Tamarin.ACBasis
import Tamarin.ACBasisAnswers
import Tamarin.ACReferenceBranch
import Tamarin.MixedUnification
import Tamarin.OperandAbstraction
import Tamarin.ResidualSearch
import Tamarin.ACSubproductReduction
import Tamarin.ContextualReduction
import Tamarin.VariantJoinPacked
import Tamarin.SymbolicNarrowing
import Tamarin.TableNarrowing
import Tamarin.MaudeUnifyDag
import Tamarin.MaudeUnifyDiophantine
import Tamarin.MaudeUnifySelection
import Tamarin.MaudeUnifyFactor
import Tamarin.MaudeUnifyAlgorithm
import Tamarin.MaudeUnifyFinish
import Tamarin.MaudeUnifyWire
import Tamarin.MaudeUnifyExport
import Tamarin.MaudeVariantsTerms
import Tamarin.MaudeVariantsMatch
import Tamarin.MaudeVariantsNarrow
import Tamarin.MaudeVariantsSearch
import Tamarin.MaudeVariantsExport
import Tamarin.TheoryMaudeVariants

-- Runtime code and contract proofs: in the import closure of TamarinRuntime,
-- or needed by a theorem of TamarinCI.
import Tamarin.LinearACMatch
import Tamarin.TermEncoding
import Tamarin.MatchingFlatAC
import Tamarin.MatchingConjunction
import Tamarin.ACResidual
import Tamarin.CompoundMatching
import Tamarin.BinaryXorClassification
import Tamarin.AtomicACPair
import Tamarin.HomogeneousContract
import Tamarin.WholeContract
import Tamarin.CallerFreshening
import Tamarin.RootExclusion
import Tamarin.FactoredAC
import Tamarin.GraphUnification
import Tamarin.ACFeasibility
import Tamarin.ACColumnSupport
import Tamarin.SortedMatchRefinement
import Tamarin.OpenMatch
import Tamarin.CompoundPartitions
import Tamarin.OpenMatchCancellation
import Tamarin.FreeTreeMatch
import Tamarin.OpenMatchAdapter
import Tamarin.MatchOrder
import Tamarin.NestedTreeMatch
import Tamarin.DHPeerComplete
import Tamarin.ACSubgroups
import Tamarin.ACUnifierExclusion
import Tamarin.NarrowingFrontier
import Tamarin.DHBase
import Tamarin.VariantJoinLeaf
import Tamarin.VariantJoinAmbient
import Tamarin.VariantJoinSubsumption
import Tamarin.VariantComposition
import Tamarin.UnifierSize
import Tamarin.DHSignedMatrix
import Tamarin.DHSignedBlocks
import Tamarin.DHSignedVariantFamily
import Tamarin.DHStaging
import Tamarin.BilinearPowerSpine
import Tamarin.ReduceViaSteps
import Tamarin.CompleteNarrowing
import Tamarin.MaudeUnifySemantics
import Tamarin.MaudeUnifySolvedFormProofs
import Tamarin.MaudeUnifySolvedForm
import Tamarin.MaudeUnifyRows
import Tamarin.MaudeUnifyClassify
import Tamarin.MaudeUnifyACStepProofs
import Tamarin.MaudeUnifyACStep
import Tamarin.MaudeUnifyFinishProofs
import Tamarin.MaudeUnifyRun
import Tamarin.MaudeUnifyBridge
import Tamarin.UnifyFamilyCheck
import Tamarin.UnifyChecked
import Tamarin.MaudeVariantsClosure
import Tamarin.MaudeVariantsSemantics
import Tamarin.MaudeVariantsSearchProofs
import Tamarin.MaudeVariantsNarrowProofs
import Tamarin.TheoryMaudeVariantsWire

-- Proofs about proposer exports and library facts: needed by
-- TamarinProposers.lean (unpinned), by tests, or by both, and by nothing above.
import Tamarin.DHTowerPacket
import Tamarin.Executable
import Tamarin.CandidateProofs
import Tamarin.SignatureTable
import Tamarin.PairingCandidateProofs
import Tamarin.FlatMatchCandidateProofs
import Tamarin.OneOpenPivot
import Tamarin.ACOwnerPivot
import Tamarin.FlatAnswerIncidence
import Tamarin.ContextRowSelection
import Tamarin.ACPivotPresentation
import Tamarin.ConjunctRefutation
import Tamarin.ConstructorVariantCandidateProofs
import Tamarin.ObservedNarrowing
import Tamarin.RuleReductionCandidateProofs
import Tamarin.GroundNarrowing
import Tamarin.GroundVariantCandidateProofs
import Tamarin.CancelCommonCandidateProofs
import Tamarin.OperandRefinement
import Tamarin.CommutativeCandidateProofs
import Tamarin.CommutativeLinear
import Tamarin.XorVariants
import Tamarin.XorFlatPacked
import Tamarin.VariantReconstruction
import Tamarin.MaskedOperandContract
import Tamarin.ProjectionCompletion
import Tamarin.ProjectedOperands
import Tamarin.CollectorMultiplicityMatching
import Tamarin.RigidSubject
import Tamarin.DHPeerPrograms
import Tamarin.ACSpanWhole
import Tamarin.MatchPrefilter
import Tamarin.SignedGraphContract

-- Needed by tests only.
import Tamarin.Reflexive
import Tamarin.IndependentUnification
import Tamarin.IdentityTable
import Tamarin.GroundSideUnification
import Tamarin.SharedOffset
import Tamarin.CompoundOffsetRefinement
import Tamarin.DenseOpening
import Tamarin.ResidualVariableWorklist
import Tamarin.ResidualRigidWorklist
import Tamarin.MixedSizeSystem
import Tamarin.BilinearMapStaging
import Tamarin.MaudeOperationRefinements
import Tamarin.MatchViaUnification

-- Needed by nothing that is built. Comments in tamarin-rs cite their theorems
-- as the argument for a Rust solver (ObservationRepresentative is also cited by
-- README.md and imported by the others; InertProductReduction and
-- InertProductVariants are cited by none, but TotalFreeVariants, which
-- TamarinCI imports without using, builds on them and on TotalFree).
import Tamarin.TotalFree
import Tamarin.InertProductReduction
import Tamarin.InertProductVariants
import Tamarin.ACMatchProfilesAdapter
import Tamarin.RepeatedACDecoder
import Tamarin.GuardedRuleBuckets
import Tamarin.ObservationRepresentative
import Tamarin.VariantFreeContext
import Tamarin.DHSignedLeaves
