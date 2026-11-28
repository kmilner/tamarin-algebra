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
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport Rewriting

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
private theorem guard_some {c : Prop} [Decidable c] {u : Unit} (h : (guard c : Option Unit) = some u) : c := by
  unfold guard at h
  split at h
  · assumption
  · cases h

/-- Every value of a reply of `answer` and every check it passed. -/
theorem answer_some {sig : Theory.Signature} {p : Theory.Packet} {extra : Array (Array UInt64)}
    {roots : Array UInt64} {w : Array (Array UInt64)} {fuel : Nat} {module : Array (Array UInt64)}
    {sides : Array UInt64} {reply : Array (Array UInt64)}
    (h : answer sig p extra roots w fuel module sides = some reply) :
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
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨mod, hmod, eqs, heqs, ex, hex, args, hargs, tn, htn, rules, hrules, u1, g1, h⟩ := h
  have g1 := guard_some g1
  obtain ⟨u2, g2, h⟩ := h
  have g2 := guard_some g2
  obtain ⟨u3, g3, h⟩ := h
  have g3 := guard_some g3
  split at h
  · next q qsorts qnames hq =>
    simp only [Option.bind_eq_some_iff, Option.bind_some] at h
    obtain ⟨⟨out, order, st⟩, hs, u4, g4, u5, g5, u6, g6, ⟨more, family⟩, henc, u7, g7, ⟨d', rs', q', members⟩,
      hin, u8, g8, u9, g9, u10, g10, h⟩ := h
    simp only [Option.pure_def, Option.some.injEq] at h
    simp only [Bool.and_eq_true] at g1
    obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := g1
    refine ⟨mod, eqs, ex, args, tn, rules, q, qsorts, qnames, out, order, st, more, family, d', rs', q', members,
      hmod, heqs, hex, hargs, htn, hrules, s1, s2, s3, s4, g2, g3, hq, hs, guard_some g4, guard_some g5,
      guard_some g6, henc, guard_some g7, hin, guard_some g8, guard_some g9, ?_, h.symm⟩
    have g10 := guard_some g10
    simp only [Bool.or_eq_true, beq_iff_eq] at g10
    exact g10
  · simp at h

end

end Tamarin.TheoryMaudeVariants
