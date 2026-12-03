import TamarinAlgebra.Maude.Variants.MaudeVariantsExport
import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Wire.TheoryWire
import TamarinAlgebra.Variants.Check.VariantClosure

/-!
# Maude's variants of the query of a variant check, as a complete family

The generator of Maude's `get variants` listings (`TamarinAlgebra.Maude.Variants.MaudeVariantsSearch`)
run on the query of a call of `tamarin_theory_variant_check`, with the
equations of the Maude module, and its family written as the family of such a
call: a reply that the check would decode.

**Request.** The theory and the observations as for `theoryVariantCheck`
(`flags free ac nodes rules extra roots`); the rank rows of
`TamarinAlgebra.MaudeVariantsExport` and a fuel, a bound on the depth of every
recursion of the search and on its number of layers; the equations of the module as
Maude reads them: node rows (`module`, in the row format of
`TamarinAlgebra.MaudeVariantsExport`) and the left and right side of each equation in
module order (`sides`). The order of the equations and the names of their
variables decide the order of Maude's listing; what the family means does not
depend on them, because the equations are checked to be the rules of the
table.

**Reply.** `#[1, n]`, then `n` further rows that extend `extra`, then one row
per variant in Maude's order: the pairs (variable row, image row) of the query
variables in Maude's order, as the family of `theoryVariantCheck` names them.
The variable `k` of a variant (Maude's `#(k+1)`) has the identifier
`2^63 + k`. `#[3, r]` when the export gives up, with a reason word `r`:
`1` the search gave up because its fuel or its work ran out (`searchGaveUp`;
the same search with the same bounds gives up again), `2` the module's
equations are not AC-coherent or an observation has a kind-level product of
an operator at the top of a left side (`notCoherent`), `3` the module's equations and the table's rules are not
instances of each other (`notSameRules`), `4` a structural check of the
module, the search or its family failed (`checkFailed`), `5` anything else
(`otherReason`). The reason is advice to the caller; no statement depends on
it. `#[0]` for a request that does not decode.

The search is that of `TamarinAlgebra.Maude.Variants.MaudeVariantsSearch` with every yes of its matcher checked
(`Theory.checked`). Before the search the export checks what the proof of its
completeness assumes of the module (`Pre`): the equations are well formed and
range restricted, an AC-headed left side absorbs one more factor
(`coherent`), every equation is an instance of a rule of the table and every
rule of the table an instance of an equation (`sameRules`), and every product
of the query whose operator is at the top of a left side has a sort
(`prodsOk`; a product of another operator may be kind-level, as a fresh
factor of a sum of naturals: no step can happen at it). After the search (`Post`): every variant the folder retained was
narrowed and listed, every variant evicted only for an evicted ancestor is
an instance of a retained one, and the substitution of every listed variant
is normal on the observed variables. Finally (`fits`) every listed variant is
well formed, clean and sorted as the query is, and its term is the normal form of the query
under its bindings; where that last check fails (equations that are not
confluent, on which reduction picks one of several normal forms), the family is
given only when the variant check `VariantCertificate.check` accepts it.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting

/-- The identifier of the variable `k` of a variant: `base + k`. -/
def base : Nat := 1 <<< 63

section
variable {y : Syms}

/-- The rows of a binding over the variables with sorts `vs`, in postfix order,
appended to `rows`, which follow `off` rows: the rows and the index of the
root. `none` for a list operator. -/
def emitD (wrap : Nat) (vs : Array SortId) (off : Nat) :
    D y → Array (Array UInt64) → Option (Array (Array UInt64) × UInt64)
  | .var k, rows =>
    some (rows.push #[0, (base + k).toUInt64, (codeOfSort (vs.getD k .msg)).toUInt64], (off + rows.size).toUInt64)
  | .atom a, rows => some (rows.push #[1, (atomArg a).toUInt64, (a % 8).toUInt64], (off + rows.size).toUInt64)
  | .free f args, rows => do
    guard (f < wrap)
    let (rows, cs) ← args.attach.foldlM (fun (rows, cs) ⟨d, _⟩ => do
      let (rows, c) ← emitD wrap vs off d rows
      pure (rows, cs.push c)) (rows, (#[] : Array UInt64))
    pure (rows.push (#[2, f.toUInt64] ++ cs), (off + rows.size).toUInt64)
  | .comm f a b, rows => do
    let (rows, ca) ← emitD wrap vs off a rows
    let (rows, cb) ← emitD wrap vs off b rows
    pure (rows.push #[3, f.toUInt64, ca, cb], (off + rows.size).toUInt64)
  | .ac f args, rows => do
    let (rows, cs) ← args.attach.foldlM (fun (rows, cs) ⟨d, _⟩ => do
      let (rows, c) ← emitD wrap vs off d rows
      pure (rows, cs.push c)) (rows, (#[] : Array UInt64))
    pure (rows.push (#[4, f.toUInt64] ++ cs), (off + rows.size).toUInt64)

/-- The further rows and the family rows of the variants `out`, whose binding
`j` is for the query variable `order[j]`, after `off` rows. -/
def encode (wrap : Nat) (qsorts : Array SortId) (qnames : Array Nat) (order : Array Nat) (off : Nat)
    (out : Array (Variant y)) : Option (Array (Array UInt64) × Array (Array UInt64)) :=
  out.foldlM (fun (more, family) v => do
    let (more, row) ← v.subst.zipIdx.foldlM (fun (more, row) (d, j) => do
      let q := order.getD j 0
      let more := more.push #[0, (qnames.getD q 0).toUInt64, (codeOfSort (qsorts.getD q .msg)).toUInt64]
      let x := (off + more.size - 1).toUInt64
      let (more, b) ← emitD wrap v.sorts off d more
      pure (more, row ++ #[x, b])) (more, (#[] : Array UInt64))
    pure (more, family.push row)) ((#[] : Array (Array UInt64)), (#[] : Array (Array UInt64)))

/-- `Syms.Sorted`, decided. -/
def sortedB (y : Syms) : Bool :=
  y.free.all fun (ins, out) => match out with
    | .top | .kind => true
    | _ => ins.all fun m => m != .top && m != .kind

section
variable [Interrupt]

/-- What the proof asks of each equation: well-formed sides, the slots of the
right side among those of the left, and a symbol at the top of the left. -/
def goodEqns (th : Theory y) : Bool :=
  th.eqs.all fun e =>
    wfD e.lhs && wfD e.rhs && e.rhs.allVars (fun j => e.lhs.vars.contains j) && (topKey e.lhs).isSome

/-- Every AC-headed left side `f(p…)` takes one more factor: the left side of
some equation has `f(p…, Y)` as an instance, `Y` a fresh variable of the sort
of `f`. Then a product with a factor more than an instance of a left side is
itself an instance of a left side, and narrowing at the products of a term
finds every step at a part of a product. -/
def coherent (th : Theory y) : Bool :=
  th.eqs.all fun e => match e.lhs with
    | .ac f ps =>
      let ext : D y := .ac f (ps ++ [.var e.sorts.size])
      let sorts := e.sorts.push (y.ac.getD f .msg).toSort
      th.eqs.any fun e' => (Tuple.make #[e'.lhs] e'.sorts).subsumesChecked th.vr (Tuple.make #[ext] sorts)
    | _ => true

/-- Every equation is an instance of a rule, every rule an instance of an
equation; each side by side with its variables numbered. -/
def sameRules (th : Theory y) (rules : List (Tuple y)) : Bool :=
  th.eqs.all (fun e => rules.any fun r =>
    r.subsumesChecked th.vr (Tuple.make #[e.lhs, e.rhs] e.sorts)) &&
  rules.all fun r => th.eqs.any fun e => (Tuple.make #[e.lhs, e.rhs] e.sorts).subsumesChecked th.vr r

end

/-- The `n` arguments of a list `cons(a₁, cons(a₂, … nil))` of the wrapper at `wrap`. -/
def unwrapList (wrap : Nat) : Nat → D y → Option (List (D y))
  | 0, .free f [] => if f = wrap + 2 then some [] else none
  | n + 1, .free f [a, rest] => if f = wrap + 1 then (unwrapList wrap n rest).map (a :: ·) else none
  | _, _ => none

/-- The `n` arguments of the fact wrapper at `wrap` (`wrapArgs`). -/
def components (wrap n : Nat) : D y → Option (List (D y))
  | .free f [c] => if f = wrap then unwrapList wrap n c else none
  | _ => none

/-- The query, as the root variant of the search stands for it before its
normal form is taken: its slots are those of the root (`root`). -/
def rootInput (th : Theory y) (qsorts : Array SortId) (qnames : Array Nat) (query : D y) (order : Array Nat) :
    D y :=
  let rq : Ranks (Sig y) := th.rt.ranks (qnames.getD · 0)
  let soq := fun i => qsorts[i]?
  let q0 := norm rq soq query
  let slotOf : Array Nat := order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j)
    (Array.replicate qsorts.size 0)
  let sorts := order.map fun i => qsorts.getD i .msg
  norm th.rt.vranks (fun j => sorts[j]?) (rename (slotOf.getD · 0) q0)

/-- The AC operator `f` is at the top of the left side of an equation. -/
def headsLhs (th : Theory y) (f : Nat) : Bool :=
  th.eqs.any fun e => match e.lhs with
    | .ac g _ => g == f
    | _ => false

/-- Every AC product of the dag whose operator is at the top of the left side
of an equation (`headsLhs`) has a sort, its variables of the sorts `vs`: what
the proof of completeness needs of a term, because only there can a step at a
part of a product happen (coherence). A product of another operator may be
kind-level. -/
def prodsOk (th : Theory y) (vs : Nat → SortId) : D y → Bool
  | .var _ => true
  | .atom _ => true
  | .free _ args => args.attach.all fun ⟨a, _⟩ => prodsOk th vs a
  | .comm _ a b => prodsOk th vs a && prodsOk th vs b
  | .ac f args =>
    (!headsLhs th f || match msortW vs (.ac f args) with
      | .top | .kind => false
      | _ => true) && args.attach.all fun ⟨a, _⟩ => prodsOk th vs a

end

/-- Every symbol of the dag is a symbol of the theory with its arity, every
name has a wire sort code and an argument that fits a word. -/
def cleanD (lay : Layout) : D lay.syms → Bool
  | .var _ => true
  | .atom a => a % 8 ≤ 4 && a / 8 < UInt64.size
  | .free f args => f < lay.wrap && lay.freeOk.getD f false &&
    args.length == (lay.syms.free.getD f (#[], .msg)).1.size && args.attach.all fun ⟨a, _⟩ => cleanD lay a
  | .comm f a b => lay.commOk.getD f false && cleanD lay a && cleanD lay b
  | .ac f args => lay.acOk.getD f false && 2 ≤ args.length && args.attach.all fun ⟨a, _⟩ => cleanD lay a

section
variable [Interrupt]

/-- What the proof asks of a listed variant: its dags well formed over its
slots, every slot of its term in a binding, its bindings and the arguments of
its term clean, each binding of a sort of its query variable and each
argument of a sort, and its term the normal form of the query instantiated
by its bindings (`rootInput` is the query over the root's slots, whose
binding `j` is for the query variable `order[j]`). Of the products of an
argument only those of an operator at the top of a left side need a sort
(`prodsOk`). -/
def fits (lay : Layout) (th : Theory lay.syms) (fuel n : Nat) (qsorts : Array SortId) (order : Array Nat)
    (qroot : D lay.syms) (v : Variant lay.syms) : Bool :=
  let inV := fun j => decide (j < v.sorts.size)
  let sorted := fun (m : MS) (S : SortId) => match m with
    | .top | .kind => false
    | m => m.le (MS.ofSort S)
  wfD v.term && v.subst.all wfD && v.term.vars.all inV && v.subst.all (fun d => d.vars.all inV) &&
  v.term.vars.all (fun j => v.subst.any fun d => d.vars.contains j) &&
  v.subst.size == order.size &&
  v.subst.zipIdx.all (fun (d, j) => cleanD lay d && sorted (msortW v.sortFn d) (qsorts.getD (order.getD j 0) .msg)) &&
  (match components lay.wrap n v.term with
   | some cs => cs.all fun c => cleanD lay c && prodsOk th v.sortFn c
   | none => false) &&
  nf th v.sortFn fuel (norm th.rt.vranks (fun j => v.sorts[j]?) (subst (fun j => v.subst.getD j (.var 0)) qroot)) ==
    some v.term

end

/-- The equations `sides` (left and right side of each) of the rows `done`. -/
def sidePairs {α : Type} (done : Array α) : List UInt64 → Option (List (α × α))
  | l :: r :: rest => do return (← done[l.toNat]?, ← done[r.toNat]?) :: (← sidePairs done rest)
  | [] => some []
  | [_] => none

/-! ### Why the export gave up

The give-up reply `#[#[3, r]]` carries one of these reason words `r`. They are
advice to the caller: no statement depends on them. -/

/-- The search gave up: its fuel or its work ran out. Running the same search
again with the same bounds gives up again. -/
def searchGaveUp : UInt64 := 1

/-- The module's equations are not AC-coherent (`coherent`), or a product of an
observation whose operator is at the top of a left side is kind-level
(`prodsOk`): the proof of completeness does not cover them. -/
def notCoherent : UInt64 := 2

/-- The module's equations and the table's rules are not instances of each
other (`sameRules`). -/
def notSameRules : UInt64 := 3

/-- A structural check of the module, the search or its family failed: an
equation with a fact wrapper at the top of its left side, a retained variant
not narrowed and listed, an orphan not an instance of a retained variant, a
variant with too many variables, a family that does not encode, does not fit
the row space or does not decode, rules that are not range restricted, a
member not normal on the observed variables, or a listed variant that does
not `fit` and a family the variant check does not accept. -/
def checkFailed : UInt64 := 4

/-- Anything else: the module or the table's rules do not decode, the
signature is not sorted, an equation is not well formed or not range
restricted. -/
def otherReason : UInt64 := 5

/-- `o`'s value, or the reason `r`. -/
def got {α : Type} (o : Option α) (r : UInt64) : Except UInt64 α :=
  match o with
  | some a => .ok a
  | none => .error r

/-- Go on when `c` holds, give up for the reason `r` otherwise. -/
def need (c : Bool) (r : UInt64) : Except UInt64 Unit :=
  if c then .ok () else .error r

section
variable [Interrupt]

/-- The reply when the observations decode, or the reason word when the
export gives up. -/
def answer (sig : Theory.Signature) (p : Theory.Packet) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (w : Array (Array UInt64)) (fuel : Nat) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Except UInt64 (Array (Array UInt64)) := do
  let lay := layout sig
  -- the module's equations, the query and the rules of the table, as dags
  let mod ← got (decodeRows lay module) otherReason
  let eqs ← got (sidePairs mod sides.toList) otherReason
  let ex ← got (decodeRows lay extra) otherReason
  let args ← got (roots.toList.mapM fun r => ex[r.toNat]?) otherReason
  let tn ← got (decodeRows lay p.ns) otherReason
  let rules ← got (sidePairs tn p.es.toList) otherReason
  let rt := rankTable lay w
  let eqns := eqs.toArray.zipIdx.map fun ((l, r), i) =>
    match numbered lay [l, r] with
    | ([l', r'], sorts, names) => mkEqn rt i sorts names l' r'
    | _ => mkEqn rt i #[] #[] l r
  let th : Theory lay.syms := { Theory.make rt eqns with checked := true }
  let ruleTuples := rules.map fun (l, r) =>
    let e := match numbered lay [l, r] with
      | ([l', r'], sorts, names) => mkEqn rt 0 sorts names l' r'
      | _ => mkEqn rt 0 #[] #[] l r
    Tuple.make #[e.lhs, e.rhs] e.sorts
  -- what the proof assumes of the module
  need (sortedB lay.syms && goodEqns th) otherReason
  need (coherent th) notCoherent
  need (sameRules th ruleTuples) notSameRules
  -- no equation has a fact wrapper at the top of its left side
  need (th.eqs.all fun e => match topKey e.lhs with
    | some (0, f) => f < lay.wrap
    | _ => true) checkFailed
  need (args.all (prodsOk th fun i => (sortOfCode (i % 8)).getD .msg)) notCoherent
  let (q, qsorts, qnames) ← got (match numbered lay [wrapArgs lay args] with
    | ([q], qsorts, qnames) => some (q, qsorts, qnames)
    | _ => none) otherReason
  -- the search
  let (out, order, st) ← got (search th fuel fuel qsorts qnames q) searchGaveUp
  need (st.folder.all fun e => e.expanded && e.listed) checkFailed
  need (st.orphans.all fun o => st.folder.any fun e => e.tup.subsumesChecked th.vr o) checkFailed
  -- the reply, read back as the check reads it
  need (out.all fun v => v.sorts.size < idLimit) checkFailed
  let (more, family) ← got (encode lay.wrap qsorts qnames order extra.size out) checkFailed
  let whole := extra ++ more
  need (p.ns.size + whole.size < UInt64.size) checkFailed
  let ⟨_, rs, q', members⟩ ← got (SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size whole)
    (roots.map (Theory.place p.ns.size whole.size)) (family.map (·.map (Theory.place p.ns.size whole.size))))
    checkFailed
  let lifted := TableAmbient.liftRules rs
  need (CheckedReduction.rangeBound lifted && lifted.all fun r => CheckedVariants.nonvar r.lhs) checkFailed
  let keys := (q'.flatMap Term.variables).eraseDups
  need (members.all fun σ => VariantCertificate.normalOn lifted keys σ) checkFailed
  -- what the proof of the closure of the family asks of the listed variants; where a
  -- variant's term is not the normal form of its query instance (equations that are not
  -- confluent), the variant check decides
  let qroot := rootInput th qsorts qnames q order
  need (out.all (fits lay th fuel args.length qsorts order qroot) ||
    VariantCertificate.check lifted q' members fuel 0 == .accepted) checkFailed
  return #[#[1, more.size.toUInt64]] ++ more ++ family

/-- The give-up reply for the reason `r`. -/
def gaveUp (r : UInt64) : Array (Array UInt64) := #[#[3, r]]

/-- The export: `#[#[0]]` for a request whose observations do not decode. -/
def run (flags : UInt64) (free : Array UInt64) (ac : UInt64) (nodes : Array (Array UInt64)) (rules : Array UInt64)
    (extra : Array (Array UInt64)) (roots : Array UInt64) (w : Array (Array UInt64)) (fuel : UInt64)
    (module : Array (Array UInt64)) (sides : Array UInt64) : Array (Array UInt64) :=
  let p := Theory.wirePacket flags free ac nodes rules
  match SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
      (roots.map (Theory.place p.ns.size extra.size)) #[] with
  | none => #[#[0]]
  | some _ =>
    match Theory.Signature.ofWire flags free ac with
    | none => #[#[0]]
    | some sig =>
      match answer sig p extra roots w fuel.toNat module sides with
      | .ok reply => reply
      | .error r => gaveUp r

end

end TamarinAlgebra.TheoryMaudeVariants
