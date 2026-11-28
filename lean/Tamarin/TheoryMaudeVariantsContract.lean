import Tamarin.TheoryMaudeVariants
import Tamarin.MaudeVariantsSearchProofs
import Tamarin.MaudeVariantsClosure
import Tamarin.TheoryFacts
import Tamarin.MaudeVariantsNarrowProofs
import Tamarin.TheoryMaudeVariantsProof

/-!
# The contract of Maude's variants of a check query

What the search `run` behind the contract export
`tamarin_theory_maude_variants` (`Executable.theoryMaudeVariants`, the search
under the caller's `poll`) replies when its caller never stops it: `#[#[0]]`
to arguments that are no signature (`run_foreign`) and to observations that do
not decode (`run_malformed`), the give-up word or a family that the variant
check decodes to the members of a complete set of variants (`run_correct`),
and never the interrupted reply (`run_answers`). `TamarinCI.lean` states the
contract of the export, `theoryMaudeVariants_foreign`, `_malformed`,
`_correct` and `_interrupted`, from these four. They are proved from two
lemmas:

* `narrow_spec`: one narrowing step of the generator finds a step for every
  reducible instance of a variant that keeps the variant's bindings normal
  (positions, coherence, the port of Maude's unifier through the shared
  canonical problems, the filter, the children); from
  `MaudeVariants.narrow_spec'`;
* `answer_reply`: what `answer` returns, given the checks it runs, is a family
  that the variant check decodes to the members of a complete set of
  variants, from `search_spec` and `narrow_spec` through the signature of the
  generator and the two row formats; from `answer_reply_of`.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants Rewriting MaudeOperations

/-! ### The two lemmas -/

/-- The decoding of the check, on the table of the theory. -/
def checkIn (sig : Theory.Signature) (nodes : Array (Array UInt64)) (rules : Array UInt64)
    (extra : Array (Array UInt64)) (roots : Array UInt64) (family : Array (Array UInt64)) :=
  let p := Theory.wirePacket sig.flags sig.free sig.ac nodes rules
  SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
    (roots.map (Theory.place p.ns.size extra.size)) (family.map (·.map (Theory.place p.ns.size extra.size)))

section
variable {y : Syms}

/-- Every AC product of the term whose operator satisfies `P` has the sort of
its operator. -/
def ProductsSorted {s : Signature} (P : s.ACSym → Prop) : Term s → Prop
  | .var _ => True
  | .atom _ => True
  | .free _ args => ∀ i, ProductsSorted P (args i)
  | .comm _ a b => ProductsSorted P a ∧ ProductsSorted P b
  | .ac f a b => (P f → HasSort (.ac f a b) (s.acSort f)) ∧ ProductsSorted P a ∧ ProductsSorted P b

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
that keeps its bindings normal, whose products of an operator at the top of a
left side (`LhsHead`) are sorted and that is reducible takes a
rewrite step after which it reduces to an instance of a child with the same
bindings. -/
def Descent (th : Theory y) (v : Variant y) (kids : Array (Variant y)) : Prop :=
  ∀ δ : Nat → Term (Sig y), (∀ j, HasSort (δ j) (v.sortFn j)) →
    (∀ d ∈ v.subst, Normal (ruleRoot th.rules) (Dag.eval δ d)) →
    ProductsSorted (LhsHead th) (Dag.eval δ v.term) →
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
  have sorted : ∀ t : Term (Sig y), ProductsSorted (LhsHead th) t → SortedProducts (LhsHead th) t := by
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

/-- A reply of `answer` on decoded observations is a family the check decodes
to the members of a complete set of variants (`answer_reply_of` in
`Tamarin.TheoryMaudeVariantsProof`, given `narrow_spec`). Where `fits` failed
the variant check accepted the family and its acceptance theorem concludes;
otherwise the listed variants reach and descend in the signature of the
generator (`gen_reach`, from `search_spec` and `narrow_spec`), the bridge
between the table's signature and the generator's carries that to a family
closed by descent over the table (`MaudeVariantsTransport.closed`), whose
members are the decoded family (`members_roundtrip`), and
`MaudeVariantsClosure.reply` concludes. -/
theorem answer_reply [Interrupt] {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {w : Array (Array UInt64)} {fuel : Nat}
    {module : Array (Array UInt64)} {sides : Array UInt64} {d rs q}
    {members0 : List (Substitution (TableAmbient.sig d))}
    (decoded : checkIn sig nodes rules extra roots #[] = some ⟨d, rs, q, members0⟩)
    {reply : Array (Array UInt64)}
    (h : answer sig (Theory.wirePacket sig.flags sig.free sig.ac nodes rules) extra roots w fuel module sides =
      .ok reply) :
    ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
      reply = #[#[1, more.size.toUInt64]] ++ more ++ family ∧
      checkIn sig nodes rules (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
      (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
        ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧ rows.length = members.length ∧
          ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
  have products {s : Signature} {P : s.ACSym → Prop} (t : Term s) : SortedProducts P t → ProductsSorted P t := by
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

/-! ### The replies of the search, from the two lemmas above

`TamarinCI.lean` states the contract of `tamarin_theory_maude_variants` from
these, through the equation between the export under a `poll` that first
says `false` and `run` under the caller that never stops it. -/

/-- Arguments that are not those of a valid signature get the reply to a
malformed request. -/
theorem run_foreign {flags free ac} (foreign : Theory.Signature.ofWire flags free ac = none)
    (nodes rules extra roots ranks fuel module sides) :
    @run Interrupt.never flags free ac nodes rules extra roots ranks fuel module sides = #[#[0]] := by
  unfold run
  dsimp only
  rw [(Theory.wire_none (nodes := nodes) (rules := rules) foreign).2.2.2]

theorem run_malformed {T : Theory.Table} {extra roots} (malformed : T.checkInput extra roots #[] = none)
    (ranks fuel module sides) :
    @run Interrupt.never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides = #[#[0]] := by
  unfold run
  dsimp only
  have := (Theory.wire_check T extra roots #[]).trans malformed
  simp only [Array.map_empty] at this
  rw [this]

/-- Whatever the ranks and the fuel, the observations of a decoded call get the
give-up word or a family that the variant check decodes, on the same table
and observations, to the members of a complete set of variants. -/
theorem run_correct {T : Theory.Table} {extra roots d rs q}
    (decoded : T.checkInput extra roots #[] = some ⟨d, rs, q, []⟩) (ranks fuel module sides) :
    (∃ r, @run Interrupt.never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides =
      #[#[3, r]]) ∨
      ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
        @run Interrupt.never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides =
          #[#[1, more.size.toUInt64]] ++ more ++ family ∧
        T.checkInput (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
        (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
          ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
            rows.length = members.length ∧
            ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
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
    | error r => exact .inl ⟨r, rfl⟩
    | ok reply =>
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

/-- The search never gives the interrupted reply `#[#[4]]`. -/
theorem run_answers (flags free ac nodes rules extra roots ranks fuel module sides) :
    @run Interrupt.never flags free ac nodes rules extra roots ranks fuel module sides ≠ #[#[4]] := by
  intro reply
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
      | error r => rw [hans] at reply; cases reply
      | ok r =>
        rw [hans] at reply
        dsimp only at reply
        obtain ⟨more, family, _, shape, _⟩ :=
          answer_reply (sig := sig) (by unfold checkIn; simpa using hd) hans
        rw [reply] at shape
        have := congrArg (fun a : Array (Array UInt64) => a[0]?) shape
        simp only [Array.append_assoc] at this
        rw [Array.getElem?_append_left (by simp)] at this
        simp at this


end Tamarin.TheoryMaudeVariants
