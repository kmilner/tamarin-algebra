import Tamarin.TheoryMaudeVariants
import Tamarin.TheoryMaudeVariantsWire
import Tamarin.TheoryFacts

/-!
# What a reply of `answer` was made from

`answer_some` names every value `answer` computes on its way to a reply and
every check it passed; `answer_checkIn` adds that the observations and the
table decoded with the reply's rows are those of the call.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport Rewriting MaudeOperations

section
variable [Interrupt]

/-- The module's equations as `answer` numbers them, in module order. -/
def eqnsOf (sig : Theory.Signature) (w : Array (Array UInt64))
    (eqs : List (D (layout sig).syms × D (layout sig).syms)) : Array (Eqn (layout sig).syms) :=
  eqs.toArray.zipIdx.map fun ((l, r), i) =>
    match numbered (layout sig) [l, r] with
    | ([l', r'], sorts, names) => mkEqn (rankTable (layout sig) w) i sorts names l' r'
    | _ => mkEqn (rankTable (layout sig) w) i #[] #[] l r

/-- The theory `answer` searches in. -/
def theoryOf (sig : Theory.Signature) (w : Array (Array UInt64))
    (eqs : List (D (layout sig).syms × D (layout sig).syms)) : MaudeVariants.Theory (layout sig).syms :=
  { MaudeVariants.Theory.make (rankTable (layout sig) w) (eqnsOf sig w eqs) with checked := true }

/-- The rules of the table as tuples, as `answer` compares them with the equations. -/
def ruleTuplesOf (sig : Theory.Signature) (w : Array (Array UInt64))
    (rules : List (D (layout sig).syms × D (layout sig).syms)) : List (Tuple (layout sig).syms) :=
  rules.map fun (l, r) =>
    let e := match numbered (layout sig) [l, r] with
      | ([l', r'], sorts, names) => mkEqn (rankTable (layout sig) w) 0 sorts names l' r'
      | _ => mkEqn (rankTable (layout sig) w) 0 #[] #[] l r
    Tuple.make #[e.lhs, e.rhs] e.sorts

omit [Interrupt] in
private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

omit [Interrupt] in
private theorem got_ok {α : Type} {o : Option α} {r : UInt64} {a : α} : got o r = .ok a ↔ o = some a := by
  cases o <;> simp [got]

omit [Interrupt] in
private theorem need_ok {c : Bool} {r : UInt64} {u : Unit} : need c r = .ok u ↔ c = true := by
  cases c <;> simp [need]

/-- Every value of a reply of `answer` and every check it passed. -/
theorem answer_some {sig : Theory.Signature} {p : Theory.Packet} {extra : Array (Array UInt64)}
    {roots : Array UInt64} {w : Array (Array UInt64)} {fuel : Nat} {module : Array (Array UInt64)}
    {sides : Array UInt64} {reply : Array (Array UInt64)}
    (h : answer sig p extra roots w fuel module sides = .ok reply) :
    ∃ (mod : Array (D (layout sig).syms)) (eqs : List (D (layout sig).syms × D (layout sig).syms))
      (ex : Array (D (layout sig).syms)) (args : List (D (layout sig).syms)) (tn : Array (D (layout sig).syms))
      (rules : List (D (layout sig).syms × D (layout sig).syms))
      (q : D (layout sig).syms) (qsorts : Array SortId) (qnames : Array Nat)
      (out : Array (Variant (layout sig).syms)) (order : Array Nat) (st : SearchSt (layout sig).syms)
      (more family : Array (Array UInt64))
      (d' : TotalUnifyWire.Dictionary) (rs' : Problem d'.sig) (q' : List (Term (TableAmbient.sig d')))
      (members : List (Substitution (TableAmbient.sig d'))),
      decodeRows (layout sig) module = some mod ∧
      sidePairs mod sides.toList = some eqs ∧
      decodeRows (layout sig) extra = some ex ∧
      roots.toList.mapM (fun r => ex[r.toNat]?) = some args ∧
      decodeRows (layout sig) p.ns = some tn ∧
      sidePairs tn p.es.toList = some rules ∧
      sortedB (layout sig).syms = true ∧
      goodEqns (theoryOf sig w eqs) = true ∧
      coherent (theoryOf sig w eqs) = true ∧
      sameRules (theoryOf sig w eqs) (ruleTuplesOf sig w rules) = true ∧
      (theoryOf sig w eqs).eqs.all (fun e => match topKey e.lhs with
        | some (0, f) => f < (layout sig).wrap
        | _ => true) = true ∧
      args.all (fun a => match msortW (fun i => (sortOfCode (i % 8)).getD .msg) a with
        | .top | .kind => false
        | _ => true) = true ∧
      numbered (layout sig) [wrapArgs (layout sig) args] = ([q], qsorts, qnames) ∧
      search (theoryOf sig w eqs) fuel fuel qsorts qnames q = some (out, order, st) ∧
      st.folder.all (fun e => e.expanded && e.listed) = true ∧
      st.orphans.all (fun o => st.folder.any fun e => e.tup.subsumesChecked (theoryOf sig w eqs).vr o) = true ∧
      out.all (fun v => v.sorts.size < idLimit) = true ∧
      encode (layout sig).wrap qsorts qnames order extra.size out = some (more, family) ∧
      p.ns.size + (extra ++ more).size < UInt64.size ∧
      SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size (extra ++ more))
        (roots.map (Theory.place p.ns.size (extra ++ more).size))
        (family.map (·.map (Theory.place p.ns.size (extra ++ more).size))) = some ⟨d', rs', q', members⟩ ∧
      (CheckedReduction.rangeBound (TableAmbient.liftRules rs') &&
        (TableAmbient.liftRules rs').all fun r => CheckedVariants.nonvar r.lhs) = true ∧
      members.all (fun σ => VariantCertificate.normalOn (TableAmbient.liftRules rs')
        (q'.flatMap Term.variables).eraseDups σ) = true ∧
      (out.all (fits (layout sig) (theoryOf sig w eqs) fuel args.length qsorts order
          (rootInput (theoryOf sig w eqs) qsorts qnames q order)) = true ∨
        VariantCertificate.check (TableAmbient.liftRules rs') q' members fuel 0 = .accepted) ∧
      reply = #[#[1, more.size.toUInt64]] ++ more ++ family := by
  unfold answer at h
  simp only [bind_ok, got_ok, need_ok] at h
  obtain ⟨mod, hmod, eqs, heqs, ex, hex, args, hargs, tn, htn, rules, hrules, u1, g1, u2, s3, u3, s4, u4, g2, u5,
    g3, ⟨q, qsorts, qnames⟩, hq, ⟨out, order, st⟩, hs, u6, g4, u7, g5, u8, g6, ⟨more, family⟩, henc, u9, g7,
    ⟨d', rs', q', members⟩, hin, u10, g8, u11, g9, u12, g10, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  simp only [Bool.and_eq_true] at g1
  obtain ⟨s1, s2⟩ := g1
  split at hq
  · next q0 qsorts0 qnames0 hq0 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    refine ⟨mod, eqs, ex, args, tn, rules, q0, qsorts0, qnames0, out, order, st, more, family, d', rs', q', members,
      hmod, heqs, hex, hargs, htn, hrules, s1, s2, s3, s4, g2, g3, hq0, hs, g4, g5, g6, henc, of_decide_eq_true g7, hin, g8, g9, ?_,
      h.symm⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at g10
    exact g10
  · cases hq

/-- The decoding of the check on the table of the theory: `checkIn` of
`Tamarin.TheoryMaudeVariantsContract`, with the same body. -/
def checkAt (sig : Theory.Signature) (nodes : Array (Array UInt64)) (rules : Array UInt64)
    (extra : Array (Array UInt64)) (roots : Array UInt64) (family : Array (Array UInt64)) :=
  let p := Theory.wirePacket sig.flags sig.free sig.ac nodes rules
  SessionVariantCheckWire.input p.ds p.ns p.es (Theory.moveRows p.ns.size extra)
    (roots.map (Theory.place p.ns.size extra.size)) (family.map (·.map (Theory.place p.ns.size extra.size)))

/-- A reply of `answer` on decoded observations: the values and checks of
`answer_some`, the call's table and observations decoded again with the
reply's rows. -/
theorem answer_checkIn {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {w : Array (Array UInt64)} {fuel : Nat}
    {module : Array (Array UInt64)} {sides : Array UInt64} {d : TotalUnifyWire.Dictionary} {rs : Problem d.sig}
    {q : List (Term (TableAmbient.sig d))} {members0 : List (Substitution (TableAmbient.sig d))}
    (decoded : checkAt sig nodes rules extra roots #[] = some ⟨d, rs, q, members0⟩)
    {reply : Array (Array UInt64)}
    (h : answer sig (Theory.wirePacket sig.flags sig.free sig.ac nodes rules) extra roots w fuel module sides =
      .ok reply) :
    ∃ (mod : Array (D (layout sig).syms)) (eqs : List (D (layout sig).syms × D (layout sig).syms))
      (ex : Array (D (layout sig).syms)) (args : List (D (layout sig).syms)) (tn : Array (D (layout sig).syms))
      (tableRules : List (D (layout sig).syms × D (layout sig).syms))
      (qd : D (layout sig).syms) (qsorts : Array SortId) (qnames : Array Nat)
      (out : Array (Variant (layout sig).syms)) (order : Array Nat) (st : SearchSt (layout sig).syms)
      (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
      decodeRows (layout sig) module = some mod ∧
      sidePairs mod sides.toList = some eqs ∧
      decodeRows (layout sig) extra = some ex ∧
      roots.toList.mapM (fun r => ex[r.toNat]?) = some args ∧
      decodeRows (layout sig) (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns = some tn ∧
      sidePairs tn (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).es.toList = some tableRules ∧
      sortedB (layout sig).syms = true ∧
      goodEqns (theoryOf sig w eqs) = true ∧
      coherent (theoryOf sig w eqs) = true ∧
      sameRules (theoryOf sig w eqs) (ruleTuplesOf sig w tableRules) = true ∧
      (theoryOf sig w eqs).eqs.all (fun e => match topKey e.lhs with
        | some (0, f) => f < (layout sig).wrap
        | _ => true) = true ∧
      args.all (fun a => match msortW (fun i => (sortOfCode (i % 8)).getD .msg) a with
        | .top | .kind => false
        | _ => true) = true ∧
      numbered (layout sig) [wrapArgs (layout sig) args] = ([qd], qsorts, qnames) ∧
      search (theoryOf sig w eqs) fuel fuel qsorts qnames qd = some (out, order, st) ∧
      st.folder.all (fun e => e.expanded && e.listed) = true ∧
      st.orphans.all (fun o => st.folder.any fun e => e.tup.subsumesChecked (theoryOf sig w eqs).vr o) = true ∧
      out.all (fun v => v.sorts.size < idLimit) = true ∧
      encode (layout sig).wrap qsorts qnames order extra.size out = some (more, family) ∧
      (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size + (extra ++ more).size < UInt64.size ∧
      checkAt sig nodes rules (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
      (CheckedReduction.rangeBound (TableAmbient.liftRules rs) &&
        (TableAmbient.liftRules rs).all fun r => CheckedVariants.nonvar r.lhs) = true ∧
      members.all (fun σ => VariantCertificate.normalOn (TableAmbient.liftRules rs)
        (q.flatMap Term.variables).eraseDups σ) = true ∧
      (out.all (fits (layout sig) (theoryOf sig w eqs) fuel args.length qsorts order
          (rootInput (theoryOf sig w eqs) qsorts qnames qd order)) = true ∨
        VariantCertificate.check (TableAmbient.liftRules rs) q members fuel 0 = .accepted) ∧
      reply = #[#[1, more.size.toUInt64]] ++ more ++ family := by
  obtain ⟨mod, eqs, ex, args, tn, tableRules, qd, qsorts, qnames, out, order, st, more, family, d', rs', q',
    members, hmod, heqs, hex, hargs, htn, hrules, s1, s2, s3, s4, g2, g3, hq, hs, g4, g5, g6, henc, small, hin,
    g8, g9, g10, shape⟩ := answer_some h
  unfold checkAt at decoded
  simp only [Array.map_empty] at decoded
  obtain ⟨ms, hr⟩ := SessionVariantCheckWire.input_extend small decoded hin
  cases hr
  exact ⟨mod, eqs, ex, args, tn, tableRules, qd, qsorts, qnames, out, order, st, more, family, _,
    hmod, heqs, hex, hargs, htn, hrules, s1, s2, s3, s4, g2, g3, hq, hs, g4, g5, g6, henc, small, hin,
    g8, g9, g10, shape⟩

/-- An accepted variant check of the members gives the third conjunct of
`answer_reply`. -/
theorem answer_checked {d : TotalUnifyWire.Dictionary} {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {members : List (Substitution (TableAmbient.sig d))} {fuel : Nat}
    (accepted : VariantCertificate.check (TableAmbient.liftRules rs) q members fuel 0 = .accepted) :
    CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
      ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧ rows.length = members.length ∧
        ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v :=
  fun canonical => VariantCertificate.accepted_reply canonical accepted

end

section
open ReferenceVariantFrontier VariantJoin
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]
  [Interrupt]

omit [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom] [Interrupt] in
/-- The checks of `answer` on the lifted rules: range restricted, no variable
left side. -/
theorem bound_vars {rules : List (Equation s)}
    (h : (CheckedReduction.rangeBound rules && rules.all fun r => CheckedVariants.nonvar r.lhs) = true) :
    ReferenceReduction.Bound rules ∧ Normalized (ruleRoot rules) Substitution.identity := by
  simp only [Bool.and_eq_true] at h
  exact ⟨(CheckedReduction.rangeBound_iff rules).mp h.1, CheckedVariants.varsNormal rules h.2⟩

/-- A substitution that `normalOn` accepts on the variables of the query is
normal on them. -/
theorem normalOn_sound {rules : List (Equation s)} (bound : ReferenceReduction.Bound rules)
    {q : List (Term s)} {σ : Substitution s}
    (h : VariantCertificate.normalOn rules (q.flatMap Term.variables).eraseDups σ = true) :
    ∀ k : Key (keysOf (fun i : Fin q.length => q[i])), Normal (ruleRoot rules) (σ.image k.val) := by
  have keys : keysOf (fun i : Fin q.length => q[i]) = (q.flatMap Term.variables).eraseDups := by
    simp only [keysOf, Fin.getElem_fin, List.ofFn_getElem]
  rw [← keys, VariantCertificate.normalOn_eq (query := fun i : Fin q.length => q[i]) ⟨σ, fun i => q[i]⟩] at h
  exact (VariantCertificate.admissible_iff bound _).mp h

end

end Tamarin.TheoryMaudeVariants
