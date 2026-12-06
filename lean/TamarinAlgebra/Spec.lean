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
import TamarinAlgebra.Spec.Wire.Matching
import TamarinAlgebra.Spec.Wire.UnifierNames
import TamarinAlgebra.Spec.Wire.Tables
import TamarinAlgebra.Spec.Wire.VariantDecision
import TamarinAlgebra.Spec.Wire.Theory

/-!
# The specification

Start here. This library answers the equational questions the Tamarin prover
used to ask a Maude process: unification, matching, reduction to normal form
and variants, modulo the commutative and associative-commutative operators of a
Tamarin theory. `TamarinAlgebra/Contract.lean` states, for every function the
prover calls, what its reply means. The definitions those statements use are
the modules imported above, in reading order. They are all a reader has to
trust to understand a claim: the solvers, the reference code and the proofs
elsewhere under `TamarinAlgebra/` are checked by Lean's kernel. The export
audit (`Tests/ExportAudit.lean`) fingerprints every definition a contract
statement depends on and fails when one changes without `SpecManifest.txt`
changing with it. Not fingerprinted here: `MaudeOperations.Reference` and the
obligations it bundles (`VerifiedUnifier`, `Matching.VerifiedMatcher`,
`MaudeOperations.VerifiedReducer`, `MaudeOperations.VerifiedVariantGenerator`,
`Problem.WellFormed`), which no statement mentions; `TotalUnifyWire.sortCode`
and `Theory.Term.argRows`, `Theory.Term.denoteArgs`, which share a module or a
mutual block with pinned definitions; and the lemmas.

The modules under `Spec/` import nothing outside it but Lean's own library,
with one exception named in step 7.

## 1. Terms and signatures (`Spec/Algebra.lean`)

A `Signature` has free operators with an arity and sorts, binary commutative
(C) and associative-commutative (AC) operators, and names (`Atom`). Sorts are
Tamarin's (`SortId`: `pub`, `fresh`, `msg`, `node`, `nat`, ordered by
`Subsort`). A `Term` is a variable, a name or an application; `HasSort` gives its
sorts, and `Term.Occurs` its variables.

## 2. Equality modulo the axioms (`Spec/Algebra.lean`, `Spec/Models.lean`)

`EquivB` is the least congruence that makes every C operator commutative and
every AC operator associative and commutative. It has no unit, idempotence,
cancellation or exponent laws: the equations of a theory are rewrite rules
(step 4), not part of B. `Model` and `EquivB.eval_eq` show that two terms are
not equal modulo B by evaluating them.

## 3. Substitutions (`Spec/Substitution.lean`)

A `Substitution` maps each variable to a term of its sort or a smaller one and
moves finitely many. Answers are compared through `Substitution.InstanceOn`
(one instantiation `δ` for all observed variables) and
`Substitution.AgreesOn` (equal images modulo B).

## 4. The four operations: what a correct answer is

* Unify (`Spec/Unification.lean`). A `Problem` is a conjunction of
  `Equation`s. A list of substitutions is a `CompleteSet` for it when every
  member solves every equation modulo B (`Sound`) and every solution, ground or
  not, is an instance of a member on all variables of the problem (`Covers`).
  A complete empty list proves that there is no solution (`complete_empty_iff`).
  `DomainRestricted` and `FreshFor` restrict which variables a member may move
  and introduce.
* Match (`Spec/Matching.lean`). A matching problem is a conjunction of
  (pattern, subject) pairs; the subject stays rigid and only the variables the
  caller lets bind may be bound. `Matching.Complete`: every answer matches,
  and every match agrees modulo B with an answer on the pattern variables.
* Reduce (`Spec/Rewriting.lean`, `Spec/MaudeOperations.lean`). A table of rules
  rewrites modulo B (`Rewriting.ruleRoot`, `StepModulo`, `Reduces`);
  `NormalForm` is a reachable irreducible result that keeps the sorts of the
  input. `MaudeOperations.ReductionReply` adds that every normal form is equal
  to the reply modulo B. `CanonicalPresentation` (terminating, confluent,
  sort-preserving) is the assumption under which a certified table is
  reduced, and `CheckedReduction.Within` bounds the rewrite paths where a
  reducer may ask for more depth.
* Variants (`Spec/Variants.lean`, `Spec/MaudeOperations.lean`,
  `Spec/VariantCheck.lean`). A `Variant` of a query is a normal substitution
  with the normal forms of the instantiated query. `CompleteVariants`: every
  normal instance of the query, with its normal forms, is covered by one
  member through one normal substitution. `MaudeOperations.VariantReply` adds
  safety of names and reconstructibility. `VariantCertificate.Closed` is the
  test the variant checker decides, and `Demand`, `Overcharged` say when it may
  run out of budget.

`MaudeOperations.Reference` puts the four together: what a total replacement
of Maude for one Tamarin module has to provide.

## 5. Statements over every table and signature

`SubtermTable.Presentation` (`Spec/SubtermTable.lean`) is the class of tables
the certifier must accept: constructor patterns whose results are subterms or
closed constructor terms. `SignatureExtension.joined` (`Spec/SignatureExtension.lean`)
adds operators and names to a signature; the `_ambient` statements say that an
answer stays correct in every such extension.

## 6. The theory of a Tamarin file (`Spec/Wire/Theory.lean`)

The prover sends the theory itself: a `Theory.Signature` (the equational
builtins `dh`, `xor`, `bp`, `mset`, `nat`, the arities of the other free
symbols, the number of user AC symbols) and a `Theory.Table` (its user rules).
From them this module builds the declarations, the builtin rules and the
packet the other decoders read, with fixed ids for every builtin symbol.

## 7. The wire layer (`Spec/Wire/`)

The exports take and return arrays of machine words. These modules say how
those words are read: `Spec/Wire/Dictionary.lean` decodes a request into a
signature and a `Problem` (with `Whole.declarations`, which reads the
declaration words; it lives in the runtime module
`TamarinAlgebra.Runtime.Wire.Whole`, the one import of `Spec/` from outside);
`Spec/Wire/Packets.lean` reads replies (`TotalUnifyWire.Packet.Decodes`) and
packed conjunctions; `Spec/Wire/Matching.lean` says which pattern variables a
matching request lets bind; `Spec/Wire/UnifierNames.lean` gives the naming
tables of `tamarin_name_unifiers`; `Spec/Wire/Tables.lean` reads rewrite tables
and sessions on a certified table, says what a certificate asserts
(`CertifiedTableWire.Certified`) and gives the replies of the certifier
(`CertifyVerdict`); `Spec/Wire/VariantDecision.lean` lists the
replies the variant check may give (`VariantCheckWire.Decision`).

## Using it from Lean

`TamarinAlgebra/Api.lean` calls the exports on terms written as Lean values.
Its statements, in the section "Typed API" of `TamarinAlgebra/Contract.lean`,
are about the denotations of those terms (`Api.Theory.denote`) in the
signature of `Spec/Wire/Theory.lean` (`Api.Theory.Sig`), with the definitions
above: `CompleteSet`, `Matching.Complete`, `CanonicalPresentation`,
`ReductionReply` and `VariantReply`. `Tests/ApiExample.lean` shows them in use.

## What is not here

The exports themselves (`TamarinAlgebra/Runtime.lean`): the contract states
their replies, so their code need not be read. The behaviour statements of
the two Maude-order exports pin their replies to reference code recorded in
`BehaviourManifest.txt`, which describes an algorithm, not a specification.
-/
