import Tamarin.TheoryMaudeVariants
import Tamarin.MaudeVariantsSearchProofs
import Tamarin.MaudeVariantsClosure
import Tamarin.TheoryFacts
import Tamarin.MaudeVariantsNarrowProofs
import Tamarin.TheoryMaudeVariantsProof

/-!
# The contract of Maude's variants of a check query (staged, not yet proved)

The statements the contract export `tamarin_theory_maude_variants`
(`Executable.theoryMaudeVariants`, below `exportFn`) is to have in
`TamarinCI.lean`, proved here from two lemmas that are still `sorry`:

* `narrow_spec`: one narrowing step of the generator finds a step for every
  reducible instance of a variant that keeps the variant's bindings normal
  (positions, coherence, the port of Maude's unifier through the shared
  canonical problems, the filter, the children);
* `answer_reply`: what `answer` returns, given the checks it runs, is a family
  that the variant check decodes to the members of a complete set of
  variants, from `search_spec` and `narrow_spec` through the signature of the
  generator and the two row formats.

This module is not imported by `Tamarin.lean`, so the export audit and the
proof root do not see it: it is the plan of the proof, checked by Lean. Build
it with `lake build Tamarin.TheoryMaudeVariantsContract`.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants Rewriting MaudeOperations

/-- The contract export: the search of `run` with the caller's `poll`. -/
def exportFn (poll : Unit → Bool) (flags : UInt64) (free : Array UInt64) (ac : UInt64)
    (nodes : Array (Array UInt64)) (rules : Array UInt64) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (w : Array (Array UInt64)) (fuel : UInt64) (module : Array (Array UInt64)) (sides : Array UInt64) :
    Array (Array UInt64) :=
  Interrupt.run poll #[#[4]] fun i => @run i flags free ac nodes rules extra roots w fuel module sides

theorem exportFn_quiet {poll : Unit → Bool} (quiet : poll () = false) :
    exportFn poll = @run Interrupt.never := by
  funext flags free ac nodes rules extra roots w fuel module sides
  exact Interrupt.run_quiet quiet _ _

/-! ### What remains to be proved -/

/-- The decoding of the check, on the table of the theory. -/
def checkIn (sig : Theory.Signature) (nodes : Array (Array UInt64)) (rules : Array UInt64)
    (extra : Array (Array UInt64)) (roots : Array UInt64) (family : Array (Array UInt64)) :=
  let p := Theory.wirePacket sig.flags sig.free sig.ac nodes rules
  SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
    (roots.map (Theory.place p.ns.size extra.size)) (family.map (·.map (Theory.place p.ns.size extra.size)))

section
variable {y : Syms}

/-- Every AC product of the term has the sort of its operator. -/
def ProductsSorted {s : Signature} : Term s → Prop
  | .var _ => True
  | .atom _ => True
  | .free _ args => ∀ i, ProductsSorted (args i)
  | .comm _ a b => ProductsSorted a ∧ ProductsSorted b
  | .ac f a b => HasSort (.ac f a b) (s.acSort f) ∧ ProductsSorted a ∧ ProductsSorted b

/-- A variant fit for narrowing: its term and bindings well formed, and every
slot of its term in one of its bindings. -/
structure GoodVariant (v : Variant y) : Prop where
  term : v.term.Wf
  subst : ∀ d ∈ v.subst, d.Wf
  slots : ∀ j ∈ v.term.vars, ∃ d ∈ v.subst, j ∈ d.vars

/-- A product with one factor more than an instance of an AC-headed left side
is an instance of a left side (what `coherent` checks). -/
def Coherent (th : Theory y) : Prop :=
  ∀ e ∈ th.eqs, ∀ f ps, e.lhs = .ac f ps → ∃ e' ∈ th.eqs,
    (Tuple.make #[e'.lhs] e'.sorts).Inst (Tuple.make #[.ac f (ps ++ [.var e.sorts.size])]
      (e.sorts.push (y.ac.getD f .msg).toSort))

/-- The children of a variant descend from it: every instance of the variant
that keeps its bindings normal, has sorted products and is reducible takes a
rewrite step after which it reduces to an instance of a child with the same
bindings. -/
def Descent (th : Theory y) (v : Variant y) (kids : Array (Variant y)) : Prop :=
  ∀ δ : Nat → Term (Sig y), (∀ j, HasSort (δ j) (v.sortFn j)) →
    (∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d)) →
    ProductsSorted (Dag.eval δ v.term) →
    ¬ Normal (ruleRoot th.rules) (Dag.eval δ v.term) →
    ∃ k ∈ kids.toList, ∃ u, StepModulo (ruleRoot th.rules) (Dag.eval δ v.term) u ∧
      ∃ η : Nat → Term (Sig y), (∀ j, HasSort (η j) (k.sortFn j)) ∧ k.subst.size = v.subst.size ∧
        (∀ j (hv : j < v.subst.size) (hk : j < k.subst.size),
          EquivB (Dag.eval δ v.subst[j]) (Dag.eval η k.subst[j])) ∧
        Reduces (ruleRoot th.rules) u (Dag.eval η k.term)

/-- The narrowing step of a good, coherent theory whose every equation is
found under the symbol at the top of its left side, has its own number
(`inj`, the canonical answers are cached by number) and has the variables of
its left side among its slots (`fits`): with a memo that satisfies an
invariant the step preserves, the children of a good variant are good and
descend from it (`MaudeVariants.narrow_spec'`). -/
theorem narrow_spec [Interrupt] {th : Theory y} (g : th.Good) (coh : Coherent th)
    (indexed : ∀ e ∈ th.eqs, ∃ k, topKey e.lhs = some k ∧ e ∈ th.at (some k))
    (inj : ∀ e ∈ th.eqs, ∀ e' ∈ th.eqs, e.idx = e'.idx → e = e')
    (fits : ∀ e ∈ th.eqs, ∀ j ∈ e.lhs.vars, j < e.sorts.size) (fuel : Nat) :
    ∃ Ok : UCache y → Prop, Ok {} ∧ (∀ c v kids c', Ok c → narrow th fuel c v = some (kids, c') → Ok c') ∧
      ∀ c v kids c', Ok c → GoodVariant v → narrow th fuel c v = some (kids, c') →
        Descent th v kids ∧ ∀ k ∈ kids.toList, GoodVariant k := by
  have e := Interrupt.eq_never ‹Interrupt›
  subst e
  obtain ⟨Ok, h0, h1, h2⟩ := narrow_spec' g coh indexed inj fits fuel
  refine ⟨Ok, h0, h1, fun c v kids c' hc gv h => ?_⟩
  obtain ⟨d, good⟩ := h2 c v kids c' hc ⟨gv.term, gv.subst, gv.slots⟩ h
  have sorted : ∀ t : Term (Sig y), ProductsSorted t → SortedProducts t := by
    intro t
    induction t with
    | var => intro; trivial
    | atom => intro; trivial
    | free f args ih => intro hp i; exact ih i (hp i)
    | comm f a b ia ib => intro hp; exact ⟨ia hp.1, ib hp.2⟩
    | ac f a b ia ib => intro hp; exact ⟨hp.1, ia hp.2.1, ib hp.2.2⟩
  exact ⟨fun δ hδ hn ps hred => d δ hδ hn (sorted _ ps) hred,
    fun k hk => ⟨(good k hk).term, (good k hk).subst, (good k hk).slots⟩⟩

end

/-- **To prove.** A reply of `answer` on decoded observations is a family the
check decodes to the members of a complete set of variants. The proof: the
checks of `answer` give a good, coherent theory whose rules are, both ways,
instances of the rules of the table, a well-sorted query and a search whose
retained variants were narrowed and listed (`search_spec`, with
`narrow_spec`); in the signature of the generator the listed variants are
then closed by descent (`MaudeVariantsClosure.Closed`) for the rules of the
theory, and through the embedding of the signature of the table into it, for
the lifted rules of the table and the observations; the rows of the reply
decode to the bindings of the listed variants, and the decoded table and
observations are those of the call without the reply's rows; the checked
normality of the members and `MaudeVariantsClosure.reply` conclude. -/
theorem answer_reply [Interrupt] {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {w : Array (Array UInt64)} {fuel : Nat}
    {module : Array (Array UInt64)} {sides : Array UInt64} {d rs q}
    {members0 : List (Substitution (TableAmbient.sig d))}
    (decoded : checkIn sig nodes rules extra roots #[] = some ⟨d, rs, q, members0⟩)
    {reply : Array (Array UInt64)}
    (h : answer sig (Theory.wirePacket sig.flags sig.free sig.ac nodes rules) extra roots w fuel module sides =
      some reply) :
    ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
      reply = #[#[1, more.size.toUInt64]] ++ more ++ family ∧
      checkIn sig nodes rules (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
      (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
        ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧ rows.length = members.length ∧
          ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
  have products {s : Signature} (t : Term s) : SortedProducts t → ProductsSorted t := by
    induction t with
    | var => intro; trivial
    | atom => intro; trivial
    | free f args ih => intro h i; exact ih i (h i)
    | comm f a b ha hb => intro h; exact ⟨ha h.1, hb h.2⟩
    | ac f a b ha hb => intro h; exact ⟨h.1, ha h.2.1, hb h.2.2⟩
  have narrowS : NarrowSpec := by
    intro y th g coh idx inj fits fuel
    obtain ⟨Ok, e, pres, each⟩ := narrow_spec g coh idx inj fits fuel
    refine ⟨Ok, e, pres, fun c v kids c' ok good hn => ?_⟩
    obtain ⟨desc, kidsGood⟩ := each c v kids c' ok ⟨good.1, good.2.1, good.2.2⟩ hn
    exact ⟨fun δ hδ hn' hps hred => desc δ hδ hn' (products _ hps) hred,
      fun k hk => ⟨(kidsGood k hk).term, (kidsGood k hk).subst, (kidsGood k hk).slots⟩⟩
  exact answer_reply_of narrowS decoded h

/-! ### The statements, from the two lemmas above

These are the statements the export is to have in `TamarinCI.lean`, with
`exportFn` for `Executable.theoryMaudeVariants`. -/

theorem theoryMaudeVariants_foreign {poll : Unit → Bool} (quiet : poll () = false) {flags free ac}
    (foreign : Theory.Signature.ofWire flags free ac = none) (nodes rules extra roots ranks fuel module sides) :
    exportFn poll flags free ac nodes rules extra roots ranks fuel module sides = #[#[0]] := by
  rw [exportFn_quiet quiet]
  unfold run
  dsimp only
  rw [(Theory.wire_none (nodes := nodes) (rules := rules) foreign).2.2.2]

theorem theoryMaudeVariants_malformed {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots} (malformed : T.checkInput extra roots #[] = none) (ranks fuel module sides) :
    exportFn poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides = #[#[0]] := by
  rw [exportFn_quiet quiet]
  unfold run
  dsimp only
  have := (Theory.wire_check T extra roots #[]).trans malformed
  simp only [Array.map_empty] at this
  rw [this]

/-- Whatever the ranks and the fuel, the observations of a decoded call get the
give-up word or a family that the variant check decodes, on the same table
and observations, to the members of a complete set of variants: the
conclusion of `theoryVariantCheck_correct` for an accepted family. -/
theorem theoryMaudeVariants_correct {poll : Unit → Bool} (quiet : poll () = false)
    {T : Theory.Table} {extra roots d rs q} (decoded : T.checkInput extra roots #[] = some ⟨d, rs, q, []⟩)
    (ranks fuel module sides) :
    exportFn poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides = #[#[3]] ∨
      ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
        exportFn poll T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides =
          #[#[1, more.size.toUInt64]] ++ more ++ family ∧
        T.checkInput (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
        (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
          ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
            rows.length = members.length ∧
            ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
  rw [exportFn_quiet quiet]
  have wire := (Theory.wire_check T extra roots #[]).trans decoded
  simp only [Array.map_empty] at wire
  unfold run
  dsimp only
  rw [wire]
  dsimp only
  cases hsig : Theory.Signature.ofWire T.flags T.free T.ac with
  | none =>
    exfalso
    rw [(Theory.wire_none (nodes := T.nodes) (rules := T.rules) hsig).2.2.2] at wire
    cases wire
  | some sig =>
    dsimp only
    cases ha : answer sig (Theory.wirePacket T.flags T.free T.ac T.nodes T.rules) extra roots ranks
      fuel.toNat module sides with
    | none => exact .inl rfl
    | some reply =>
      right
      have fields : sig.flags = T.flags ∧ sig.free = T.free ∧ sig.ac = T.ac := by
        unfold Theory.Signature.ofWire at hsig
        dsimp only at hsig
        split at hsig
        · next hc =>
          simp only [Option.some.injEq] at hsig
          subst hsig
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hc.1, rfl, rfl⟩
        · cases hsig
      have same : Theory.wirePacket T.flags T.free T.ac T.nodes T.rules =
          Theory.wirePacket sig.flags sig.free sig.ac T.nodes T.rules := by
        rw [fields.1, fields.2.1, fields.2.2]
      rw [same] at wire ha
      obtain ⟨more, family, members, shape, dec, sem⟩ :=
        answer_reply (sig := sig) (by unfold checkIn; simpa using wire) ha
      refine ⟨more, family, members, by simpa using shape, ?_, sem⟩
      rw [← (Theory.wire_check T (extra ++ more) roots family), same]
      exact dec

/-- The interrupted reply `#[#[4]]` is given exactly when the caller's `poll`
says stop. -/
theorem theoryMaudeVariants_interrupted (poll : Unit → Bool) (flags free ac nodes rules extra roots ranks fuel
    module sides) :
    exportFn poll flags free ac nodes rules extra roots ranks fuel module sides = #[#[4]] ↔ poll () = true := by
  constructor
  · intro reply
    cases quiet : poll () with
    | true => rfl
    | false =>
      exfalso
      rw [exportFn_quiet quiet] at reply
      unfold run at reply
      dsimp only at reply
      split at reply
      · cases reply
      · next val hd =>
        obtain ⟨d, rs, q, members⟩ := val
        split at reply
        · cases reply
        · next sig hsig =>
          have fields : sig.flags = flags ∧ sig.free = free ∧ sig.ac = ac := by
            unfold Theory.Signature.ofWire at hsig
            dsimp only at hsig
            split at hsig
            · next hc =>
              simp only [Option.some.injEq] at hsig
              subst hsig
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exact ⟨hc.1, rfl, rfl⟩
            · cases hsig
          obtain ⟨hf, hfr, ha⟩ := fields
          subst hf hfr ha
          cases hans : answer sig (Theory.wirePacket sig.flags sig.free sig.ac nodes rules) extra roots ranks
            fuel.toNat module sides with
          | none => rw [hans] at reply; cases reply
          | some r =>
            rw [hans] at reply
            simp only [Option.getD_some] at reply
            obtain ⟨more, family, _, shape, _⟩ :=
              answer_reply (sig := sig) (by unfold checkIn; simpa using hd) hans
            rw [reply] at shape
            have := congrArg (fun a : Array (Array UInt64) => a[0]?) shape
            simp only [Array.append_assoc] at this
            rw [Array.getElem?_append_left (by simp)] at this
            simp at this
  · intro stop
    unfold exportFn
    exact Interrupt.run_stopped stop _ _

end Tamarin.TheoryMaudeVariants
