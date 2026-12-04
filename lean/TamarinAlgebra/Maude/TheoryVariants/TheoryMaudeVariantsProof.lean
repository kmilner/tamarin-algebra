import TamarinAlgebra.Maude.Variants.MaudeVariantsTransport
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsGen
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsAgree
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsDecode
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsRoundTrip
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsEqns

/-!
# The reply of the Maude variants export, given one narrowing step

`answer_reply_of`: what `answer` returns is a family that the variant check
decodes, on the table and observations of the call, to the members of a
complete set of variants, assuming the statement of one narrowing step
(`NarrowSpec`). Where the variant check decided (`fits` failed), its
acceptance theorem concludes. Otherwise, in the signature of the generator the
listed variants reach and descend (`gen_reach`); the bridge between the
table's signature and the generator's (`bridge`, from the agreement of the
dictionary with the layout and the checked instances between the module's
equations and the table's rules) carries that to a family closed by descent
over the table (`MaudeVariantsTransport.closed`), whose members are the decoded
family (`members_roundtrip`), and `MaudeVariantsClosure.reply` concludes.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting MaudeOperations MaudeVariantsReach
  ReferenceVariantFrontier VariantJoin MaudeVariantsClosure

/-- `embT` of a substitution. -/
def embSubst {d : TotalUnifyWire.Dictionary} {lay : Layout} (ag : TheoryMaudeVariants.Agree d lay) (σ : Substitution (TableAmbient.sig d)) :
    Substitution (Sig lay.syms) where
  image v := embT d lay (σ.image v)
  support := σ.support
  outside v h := by rw [σ.outside v h]; rfl
  sorted v := embT_sort ag (σ.sorted v)

/-- The cleanliness checks of `fits`. -/
theorem fits_clean [Interrupt] {lay : Layout} {th : Theory lay.syms} {fuel n : Nat} {qsorts : Array SortId}
    {order : Array Nat} {qroot : D lay.syms} {v : Variant lay.syms}
    (h : fits lay th fuel n qsorts order qroot v = true) :
    (∀ b ∈ v.subst, cleanD lay b = true) ∧ ∀ c ∈ (components lay.wrap n v.term).getD [], cleanD lay c = true := by
  simp only [fits, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h7⟩, h8⟩, _⟩ := h
  constructor
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hb
    have hz : j < v.subst.zipIdx.size := by simpa using hj
    have := (Array.all_eq_true.mp h7) j hz
    simp only [Array.getElem_zipIdx, Bool.and_eq_true] at this
    exact this.1
  · split at h8
    · next cs hcs =>
      rw [hcs]
      intro c hc
      exact ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h8 c hc)).1
    · cases h8

theorem ofFn_getElem_eq {α : Type} {n : Nat} (l : List α) (h : n = l.length) :
    List.ofFn (fun i : Fin n => l[i.val]'(h ▸ i.2)) = l := by
  subst h
  exact List.ofFn_getElem

variable [Interrupt]

theorem answer_reply_of (narrowS : NarrowSpec) {sig : Theory.Signature} {nodes : Array (Array UInt64)}
    {rules : Array UInt64} {extra : Array (Array UInt64)} {roots : Array UInt64} {w : Array (Array UInt64)}
    {fuel : Nat} {module : Array (Array UInt64)} {sides : Array UInt64} {d : TotalUnifyWire.Dictionary}
    {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {members0 : List (Substitution (TableAmbient.sig d))}
    (decoded : checkAt sig nodes rules extra roots #[] = some ⟨d, rs, q, members0⟩)
    {reply : Array (Array UInt64)}
    (h : answer sig (Theory.wirePacket sig.flags sig.free sig.ac nodes rules) extra roots w fuel module sides =
      .ok reply) :
    ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
      reply = #[#[1, more.size.toUInt64]] ++ more ++ family ∧
      checkAt sig nodes rules (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
      (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
        ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧ rows.length = members.length ∧
          ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) := by
  obtain ⟨_, eqs, ex, args, tn, tableRules, qd, qsorts, qnames, out, order, st, more, family, members,
    _, _, hex, hargs, htn, hrules, hsorted, hgood, hcoh, hsame, hinert, _, hnum, hs, hnarrowed, horph,
    hsizes, henc, hsmall, hdec, hbv, hnormal, hfin, hreply⟩ := answer_checkIn decoded h
  refine ⟨more, family, members, hreply, hdec, fun canonical => ?_⟩
  by_cases hacc : VariantCertificate.check (TableAmbient.liftRules rs) q members fuel 0 = .accepted
  · exact answer_checked hacc canonical
  have hfits := hfin.resolve_right hacc
  let lay := layout sig
  let th := theoryOf sig w eqs
  have ag : TheoryMaudeVariants.Agree d lay := agree_layout hdec
  have small0 : (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size + extra.size < UInt64.size := by
    simp only [Array.size_append] at hsmall; omega
  obtain ⟨hlen, hq, hargsOk⟩ := query_agree small0 hex hargs decoded ag
  have rm : RulesMatch d lay rs th := rules_match htn hrules hsorted hsame hdec ag
  have g : th.Good := theory_good hsorted hgood
  obtain ⟨hinj, hnames⟩ := order_facts hnum hs (fun a ha s hs => (hargsOk a ha).2.2 s hs)
  have fitAll (v) (hv : v ∈ out.toList) := Array.all_eq_true'.mp hfits v (by simpa using hv)
  obtain ⟨hmlen, hagree⟩ := members_roundtrip henc hdec hsmall ag
    (fun v hv => by simpa using Array.all_eq_true'.mp hsizes v (by simpa using hv))
    (fun v hv => ⟨(fits_spec (fitAll v hv)).size, fun b hb =>
      ⟨(fits_clean (fitAll v hv)).1 b hb, (fits_spec (fitAll v hv)).subst_in b hb⟩⟩)
    hinj hnames
  have hm (i : Fin out.size) : i.val < members.length := by rw [hmlen]; exact i.2
  let σ : Fin out.size → Substitution (Sig lay.syms) := fun i => embSubst ag (members[i.val]'(hm i))
  have reach := gen_reach narrowS g (theory_coherent hsorted hcoh) (theory_indexed hgood) (theory_inert hinert)
    theory_inj theory_lhs_slots (fun a ha => ⟨(hargsOk a ha).1, (hargsOk a ha).2.1,
      fun s hs => ((hargsOk a ha).2.2 s hs).1⟩) hnum hs hnarrowed horph hfits σ
    (fun i j hj => hagree i.val i.2 (hm i) j hj)
  have bv := bound_vars hbv
  let B := bridge ag rm g
  have hqi (i : Fin args.length) : i.val < q.length := by rw [← hlen]; exact i.2
  let qT : Fin args.length → Term (TableAmbient.sig d) := fun i => q[i.val]'(hqi i)
  have qeq : List.ofFn qT = q := ofFn_getElem_eq q hlen
  let pT : Fin out.size → Point (TableAmbient.sig d) args.length := fun i =>
    ⟨members[i.val]'(hm i), fun k => backT d lay (valuesOf lay.wrap args.length (out[i.val]'i.2) k)⟩
  let pG : Fin out.size → Point (Sig lay.syms) args.length := fun i =>
    ⟨σ i, valuesOf lay.wrap args.length (out[i.val]'i.2)⟩
  have corr (i : Fin out.size) : Corr B qT (pT i) (pG i) := by
    refine ⟨fun k => .refl _, fun k => ?_⟩
    have hv : (out[i.val]'i.2) ∈ out.toList := by simp
    change EquivB (embT d lay (backT d lay (valuesOf lay.wrap args.length (out[i.val]'i.2) k)))
      (valuesOf lay.wrap args.length (out[i.val]'i.2) k)
    unfold valuesOf
    rw [embT_backT_eval ag (ρ := slotTerm (out[i.val]'i.2)) (fun j => ⟨_, rfl⟩)]
    · exact .refl _
    · cases hc : components lay.wrap args.length (out[i.val]'i.2).term with
      | none => simp [cleanD]
      | some cs =>
        have each := (fits_clean (fitAll _ hv)).2
        rw [hc] at each
        simp only [Option.getD_some] at each ⊢
        rw [List.getD_eq_getElem?_getD]
        cases hk : cs[k.val]? with
        | none => simp [cleanD]
        | some c => exact each c (List.mem_of_getElem? hk)
  have hkeys : keysOf qT = keysOf (fun i : Fin q.length => q[i]) := by
    have e : List.ofFn (fun i : Fin q.length => q[i]) = q := List.ext_getElem (by simp) (by simp)
    unfold keysOf
    rw [qeq, e]
  have closed : Closed (TableAmbient.liftRules rs) qT (List.ofFn pT) := by
    refine MaudeVariantsTransport.closed B (qG := fun i : Fin args.length => Dag.eval rawTerm args[i])
      (fun i => hq i.val (hqi i) i.2) (mG := List.ofFn pG) ?_ ?_ ?_ reach
    · intro p hp k
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hmem : members[i.val]'(hm i) ∈ members := List.getElem_mem _
      exact normalOn_sound bv.1 (List.all_eq_true.mp hnormal _ hmem) ⟨k.val, hkeys ▸ k.2⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, corr i⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, corr i⟩
  obtain ⟨rows, hrep, hlen', hpairs⟩ := MaudeVariantsClosure.reply bv.1 canonical bv.2 closed
  have hmap : (List.ofFn pT).map (·.assignment) = members := by
    rw [List.map_ofFn]
    exact ofFn_getElem_eq members hmlen.symm
  rw [hmap, qeq] at hpairs
  rw [qeq] at hrep
  refine ⟨rows, hrep, ?_, hpairs⟩
  rw [hlen', List.length_ofFn, hmlen]

end TamarinAlgebra.TheoryMaudeVariants
