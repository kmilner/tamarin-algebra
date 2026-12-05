import TamarinAlgebra.Api.Unify

/-! # Certification and reduction

`table_certified`: when `certify` accepts a theory, the table of its export
decodes, over exactly the declarations of the theory and no name, to rules
whose lift into every name is `Theory.equations`, and the certificate holds of
them. `certify_sound_of`, `certify_mono_of`, `certify_rejected_of`,
`certify_rejected_mono_of` and `reduce_correct_of` derive the typed statements
from what the contract says of the exports (`theoryCertify_sound`,
`theoryCertify_mono`, `theoryCertify_rejected`, `theoryCertify_rejected_mono`,
`theoryReduce_certified`, `theoryReduce_malformed`), taken as hypotheses. -/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting MaudeOperations

/-! ## Tables without names -/

theorem code_ne_one (S : TamarinAlgebra.Theory.Signature) (f : Symbol) : ((f.code S).getD (0, 0)).1 ≠ 1 := by
  cases h : f.code S with
  | none => decide
  | some c =>
    obtain ⟨k, w⟩ := c
    rcases code_kind h with rfl | rfl | rfl <;> simp

theorem atomOf_app {k w : UInt64} (cs : Array UInt64) (hk : k ≠ 1) : atomOf (#[k, w] ++ cs) = none := by
  unfold atomOf
  split
  · rename_i id s h
    simp only [Array.toList_append, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 hk
  · rfl

mutual
theorem rows_atoms (S : TamarinAlgebra.Theory.Signature) :
    ∀ (t : Term) (R : Array (Array UInt64)), t.hasName = false →
      (t.rows S R).toList.filterMap atomOf = R.toList.filterMap atomOf
  | .var id s, R, _ => by simp [Term.rows, atomOf]
  | .name .., _, h => by simp [Term.hasName] at h
  | .app f args, R, h => by
    obtain ⟨S₁, cs, ha⟩ := argRows_prefix S args R #[]
    have inner := argRows_atoms S args R #[] h
    rw [ha] at inner
    simp only [Term.rows, ha, Array.toList_push, List.filterMap_append, inner,
      atomOf_app _ (code_ne_one S f), List.filterMap_cons, List.filterMap_nil, List.append_nil]

theorem argRows_atoms (S : TamarinAlgebra.Theory.Signature) :
    ∀ (ts : List Term) (R : Array (Array UInt64)) (roots : Array UInt64), Term.hasNameArgs ts = false →
      (Term.argRows S ts R roots).1.toList.filterMap atomOf = R.toList.filterMap atomOf
  | [], R, roots, _ => rfl
  | t :: ts, R, roots, h => by
    simp only [Term.hasNameArgs, Bool.or_eq_false_iff] at h
    simp only [Term.argRows]
    rw [argRows_atoms S ts _ _ h.2, rows_atoms S t R h.1]
end

theorem atomsOf_encode (S : TamarinAlgebra.Theory.Signature) (ts : List Term) (h : Term.hasNameArgs ts = false) :
    atomsOf (encode S ts).1 = [] := by
  unfold atomsOf encode
  rw [argRows_atoms S ts #[] #[] h]
  rfl

theorem hasNameArgs_sides : ∀ {eqs : List (Term × Term)}, (eqs.all fun e => !e.1.hasName && !e.2.hasName) = true →
    Term.hasNameArgs (sides eqs) = false
  | [], _ => rfl
  | e :: eqs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have : sides (e :: eqs) = e.1 :: e.2 :: sides eqs := rfl
    rw [this]
    simp only [Term.hasNameArgs, h.1.1, h.1.2, hasNameArgs_sides h.2, Bool.or_self]

theorem toApi_nil_term {ds : List Whole.Decl} (t : TamarinAlgebra.Term (Amb ds [])) : (toApi (ds := ds) []).term t = t :=
  AtomMap.term_id _ (fun a => by
    rcases a with a | a
    · exact (List.not_mem_nil a.property).elim
    · rfl) t

theorem equations_some {T : Theory} {R : Problem T.Sig} (h : T.equations = some R) :
    (T.rules.all fun e => !e.1.hasName && !e.2.hasName) = true ∧
      ∃ bs us, T.signature.builtinEquations (dictionary T.signature) = some bs ∧ T.problem T.rules = some us ∧
        R = TableAmbient.liftRules bs ++ us := by
  unfold Theory.equations at h
  by_cases nf : (T.rules.all fun e => !e.1.hasName && !e.2.hasName) = true
  · refine ⟨nf, ?_⟩
    simp only [nf, guard, ite_true, Option.bind_eq_bind, Option.pure_def] at h
    cases hb : T.signature.builtinEquations (dictionary T.signature) with
    | none => simp [hb] at h
    | some bs =>
      cases hu : T.problem T.rules with
      | none => simp [hb, hu] at h
      | some us =>
        simp only [hb, hu, Option.bind_some, Option.some.injEq] at h
        exact ⟨bs, us, rfl, rfl, h.symm⟩
  · simp [nf, guard, failure] at h

theorem tableWire_some {decls : Array UInt64} {nodes : Array (Array UInt64)} {pairs : Array UInt64}
    {d : Dictionary} {us : Problem d.sig} (h : TableWire.input decls nodes pairs #[] = some ⟨d, us, []⟩) :
    ∃ ts, graph decls nodes = some ⟨d, ts⟩ ∧ equations ts pairs.toList = some us := by
  unfold TableWire.input at h
  cases hg : graph decls nodes with
  | none => simp [hg] at h
  | some g =>
    obtain ⟨d', ts⟩ := g
    cases he : equations ts pairs.toList with
    | none => simp [hg, he] at h
    | some us' =>
      simp only [hg, he, Option.bind_eq_bind, Option.bind_some, List.mapM_nil,
        Option.pure_def, Option.some.injEq] at h
      cases h
      exact ⟨ts, rfl, he⟩

/-- `certify` accepts exactly when the theory is well formed, its table fits in
words and the export accepts that table at the clamped budget. -/
theorem certify_accepted {T : Theory} {budget : Nat} :
    certify T budget = .accepted ↔ T.wellFormed = true ∧ T.encodable = true ∧
      Executable.theoryCertify T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules (clamp budget) =
        .accepted := by
  unfold certify
  cases T.wellFormed <;> cases T.encodable <;> simp

theorem clamp_toNat (n : Nat) : (clamp n).toNat = min n (UInt64.size - 1) := by
  have size : UInt64.size = 18446744073709551616 := rfl
  unfold clamp
  split
  · rename_i lt
    simp [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    omega
  · simp [size]
    omega

theorem clamp_le {b b' : Nat} (le : b ≤ b') : clamp b ≤ clamp b' := by
  rw [UInt64.le_iff_toNat_le, clamp_toNat, clamp_toNat]
  omega

/-- `certify` is monotone in the budget, from what `theoryCertify_mono` says of
the export it calls. -/
theorem certify_mono_of
    (mono : ∀ {flags free ac nodes rules} {fuel fuel' : UInt64},
      Executable.theoryCertify flags free ac nodes rules fuel = .accepted → fuel ≤ fuel' →
      Executable.theoryCertify flags free ac nodes rules fuel' = .accepted)
    {T : Theory} {budget budget' : Nat} (h : certify T budget = .accepted) (le : budget ≤ budget') :
    certify T budget' = .accepted := by
  obtain ⟨wf, enc, hit⟩ := certify_accepted.mp h
  exact certify_accepted.mpr ⟨wf, enc, mono hit (clamp_le le)⟩

/-- A rejection by `certify` holds at every larger budget, from what
`theoryCertify_rejected_mono` says of the export it calls. -/
theorem certify_rejected_mono_of
    (mono : ∀ {flags free ac nodes rules} {fuel fuel' : UInt64},
      Executable.theoryCertify flags free ac nodes rules fuel = .rejected → fuel ≤ fuel' →
      Executable.theoryCertify flags free ac nodes rules fuel' = .rejected)
    {T : Theory} {budget budget' : Nat} (h : certify T budget = .rejected) (le : budget ≤ budget') :
    certify T budget' = .rejected := by
  unfold certify at h ⊢
  by_cases ok : (T.wellFormed && T.encodable) = true
  · simp only [ok, ite_true] at h ⊢
    exact mono h (clamp_le le)
  · simp [ok]

/-- A theory `certify` rejects at a budget is accepted at no budget, from what
`theoryCertify_rejected` says of the export it calls. -/
theorem certify_rejected_of
    (never : ∀ {flags free ac nodes rules} {fuel : UInt64},
      Executable.theoryCertify flags free ac nodes rules fuel = .rejected → ∀ fuel',
      Executable.theoryCertify flags free ac nodes rules fuel' ≠ .accepted)
    {T : Theory} {budget : Nat} (h : certify T budget = .rejected) (budget' : Nat) :
    certify T budget' ≠ .accepted := by
  unfold certify at h ⊢
  by_cases ok : (T.wellFormed && T.encodable) = true
  · simp only [ok, ite_true] at h ⊢
    exact never h _
  · simp [ok]

/-- When `certify` accepts a theory, its table decodes, over the declarations
of the theory and no name, to rules certified by the certificate, and their
lift into every name is `Theory.equations`. -/
theorem table_certified
    (sound : ∀ {T : TamarinAlgebra.Theory.Table} {fuel : UInt64},
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted →
      ∃ d rs, T.input = some ⟨d, rs, []⟩ ∧ CertifiedTableWire.Certified rs)
    {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    T.signature.valid ∧ T.encodable ∧
      Executable.theoryCertify T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules (clamp budget) = .accepted ∧
      ∃ rs, T.table.input = some ⟨dictionary T.signature, rs, []⟩ ∧
        T.equations = some (TableAmbient.liftRules rs) ∧ CertifiedTableWire.Certified rs := by
  obtain ⟨wf, enc, hit⟩ := certify_accepted.mp h
  simp only [Theory.wellFormed, Bool.and_eq_true, Option.isSome_iff_exists] at wf
  obtain ⟨valid, R, hR⟩ := wf
  refine ⟨valid, enc, hit, ?_⟩
  obtain ⟨nf, bs, us, hbs, hus, rfl⟩ := equations_some hR
  obtain ⟨d, rs, hin, cert⟩ := sound (T := T.table) hit
  obtain ⟨bs', us', hbs', hrs, _, small⟩ := TamarinAlgebra.Theory.input_rules hin
  simp only [Theory.encodable, Bool.and_eq_true, decide_eq_true_eq] at enc
  obtain ⟨ts, hgr, heqs⟩ := tableWire_some (small enc.2)
  obtain ⟨ys, hys, hpair⟩ := problem_sides hus
  obtain ⟨bs₀, xs, hg, hxs, rxs⟩ := graph_decode valid hys enc.1
  have same := hg.symm.trans hgr
  simp only [Option.some.injEq] at same
  have hA := atomsOf_encode T.signature (sides T.rules) (hasNameArgs_sides nf)
  cases same
  generalize atomsOf (encode T.signature (sides T.rules)).1 = A at *
  subst hA
  have e1 : (T.table).builtinEquations (dictionary T.signature) = T.signature.builtinEquations (dictionary T.signature) := rfl
  rw [e1, hbs] at hbs'
  cases hbs'
  refine ⟨rs, hin, ?_, cert⟩
  have hu := equations_eq bs₀ _ xs hxs
  have heqs' : equations bs₀ (encode T.signature (sides T.rules)).2.toList = some us' := heqs
  rw [heqs'] at hu
  obtain ⟨p, hp, hpP⟩ := pairUp_api rxs hpair
  rw [← hu] at hp
  cases hp
  rw [hR, hrs, ← hpP]
  simp only [TableAmbient.liftRules, SignatureExtension.query, List.map_append, AtomMap.problem, List.map_map,
    Option.some.injEq]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, AtomMap.equation, toApi_nil_term]

/-- `certify`, from what `theoryCertify_sound` says of the export it calls. -/
theorem certify_sound_of
    (sound : ∀ {T : TamarinAlgebra.Theory.Table} {fuel : UInt64},
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted →
      ∃ d rs, T.input = some ⟨d, rs, []⟩ ∧ CertifiedTableWire.Certified rs)
    {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    ∃ R, T.equations = some R ∧ ReferenceReduction.Bound R ∧ CanonicalPresentation (ruleRoot R) ∧
      FiniteVariantProperty (ruleRoot R) := by
  obtain ⟨_, _, _, rs, _, heq, cert⟩ := table_certified sound h
  exact ⟨_, heq, cert⟩

/-! ## The terms of a call -/

theorem reduceInput_some {T : TamarinAlgebra.Theory.Table} {extra : Array (Array UInt64)} {root : UInt64}
    {d : Dictionary} {rs : Problem d.sig} {t : TamarinAlgebra.Term (TableAmbient.sig d)}
    (h : T.reduceInput extra root = some ⟨d, rs, t⟩) :
    ∃ ts more, graph T.packet.ds T.packet.ns = some ⟨d, ts⟩ ∧ SessionWire.extend ts (T.further extra) = some more ∧
      SessionWire.fetch ts more (T.term extra root).toNat = some t := by
  unfold TamarinAlgebra.Theory.Table.reduceInput at h
  split at h
  case isFalse => cases h
  unfold SessionReductionWire.input at h
  cases hg : graph T.packet.ds T.packet.ns with
  | none => simp [hg] at h
  | some g =>
    obtain ⟨d', ts⟩ := g
    simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, more, hmore, t', ht', same⟩ := h
    cases same
    exact ⟨ts, more, rfl, hmore, ht'⟩

theorem graph_size {decls : Array UInt64} {ns : Array (Array UInt64)} {d : Dictionary}
    {ts : Array (TamarinAlgebra.Term d.sig)} (h : graph decls ns = some ⟨d, ts⟩) : ts.size = ns.size := by
  obtain ⟨_, _, hf⟩ := graph_some h
  have := (fold_extends _ _ _ _ hf).1
  simpa using this

/-- The further rows of a call on a table without names, encoded from
denoting terms, decode to their denotations. -/
theorem extend_decode {S : TamarinAlgebra.Theory.Signature} (base : Array (TamarinAlgebra.Term (dictionary S).sig))
    {ts : List Term} {ys : List (TamarinAlgebra.Term (Sig S))} (hys : denoteArgs S ts = some ys)
    (enc : encodable S ts = true) (small : base.size + (encode S ts).1.size < UInt64.size) :
    ∃ more, SessionWire.extend base (TamarinAlgebra.Theory.moveRows base.size (encode S ts).1) = some more ∧
      more.size = (encode S ts).1.size ∧ (encode S ts).2.toList.mapM (fun i => more[i.toNat]?) = some ys := by
  simp only [encodable, Bool.and_eq_true] at enc
  have shape : Term.argRows S ts #[] #[] = (#[] ++ (encode S ts).1, #[] ++ (encode S ts).2) := by
    simp [encode]
  obtain ⟨b, hb, xs, hxs, rxs⟩ := argRows_decode (sessionDecoder base (encode S ts).1.toList)
    (Nat.sub_le _ _) ts ys hys enc.1 #[] #[] _ _ #[] shape rfl
    (by simp only [Array.empty_append]; omega) (fun _ h => h)
  refine ⟨b, by rw [extend_eq]; exact hb, ?_, ?_⟩
  · have := (fold_extends _ _ _ _ hb).1
    simpa using this
  · rw [aligned_eq rxs]
    exact hxs

theorem readTerm_decodes {d : Dictionary} {reply : Array (Array UInt64)} {u : TamarinAlgebra.Term (TableAmbient.sig d)}
    (h : SessionWire.Decodes d reply u) : readTerm d reply = some u := by
  obtain ⟨words, tokens, rfl, htok, hex⟩ := h
  simp [readTerm, htok, hex]

/-- `reduce`, from what `theoryCertify_sound`, `theoryReduce_certified` and
`theoryReduce_malformed` say of the exports it calls. -/
theorem reduce_correct_of
    (sound : ∀ {T : TamarinAlgebra.Theory.Table} {fuel : UInt64},
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted →
      ∃ d rs, T.input = some ⟨d, rs, []⟩ ∧ CertifiedTableWire.Certified rs)
    (certified : ∀ {T : TamarinAlgebra.Theory.Table} {extra root n d rs t budget},
      T.reduceInput extra root = some ⟨d, rs, t⟩ →
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted →
      SessionReductionWire.Answer d rs t
          (Executable.theoryReduce never T.flags T.free T.ac T.nodes T.rules extra root n) ∨
        Executable.theoryReduce never T.flags T.free T.ac T.nodes T.rules extra root n = #[#[3]])
    (malformed : ∀ {T : TamarinAlgebra.Theory.Table} {extra root}, T.reduceInput extra root = none → ∀ n,
      Executable.theoryReduce never T.flags T.free T.ac T.nodes T.rules extra root n = #[#[0]])
    {T : Theory} {budget : Nat} {t : Term} {fuel : Nat} {u : Term}
    (c : certify T budget = .accepted) (h : reduce T t fuel = .answer u) :
    ∃ R t' u', T.equations = some R ∧ T.denote t = some t' ∧ T.denote u = some u' ∧
      ReductionReply (ruleRoot R) t' u' := by
  obtain ⟨valid, _, hit, rs, hin, heq, _⟩ := table_certified sound c
  simp only [reduce] at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isSome_iff_exists] at c1 c2
  obtain ⟨_, y, hy⟩ := c1
  simp only [Theory.callFits, Bool.and_eq_true, decide_eq_true_eq] at c2
  obtain ⟨⟨_, enc⟩, small⟩ := c2
  split at h
  case h_2 => cases h
  rename_i u0 hread
  cases h
  cases hred : T.table.reduceInput (encode T.signature [t]).1 ((encode T.signature [t]).2.getD 0 0) with
  | none =>
    rw [malformed hred] at hread
    simp [readTerm] at hread
  | some r =>
    obtain ⟨d', rs', t'⟩ := r
    have hin' := TamarinAlgebra.Theory.reduceInput_table hred
    rw [hin] at hin'
    simp only [Option.some.injEq] at hin'
    cases hin'
    rcases certified hred hit with ⟨u1, dec, reply⟩ | gave
    · rw [readTerm_decodes dec] at hread
      simp only [Option.some.injEq] at hread
      subst hread
      refine ⟨_, t', u1, heq, ?_, ?_, reply⟩
      · obtain ⟨ts, more, hg, hext, hfetch⟩ := reduceInput_some hred
        have hys : denoteArgs T.signature [t] = some [y] := by
          simp only [denoteArgs, Theory.denote] at hy ⊢
          simp [hy]
        have tsSize := graph_size hg
        obtain ⟨more', hext', moreSize, hroots⟩ := extend_decode ts hys enc (by rw [tsSize]; exact small)
        have hfurther : T.table.further (encode T.signature [t]).1 =
            TamarinAlgebra.Theory.moveRows ts.size (encode T.signature [t]).1 := by
          rw [tsSize]
          rfl
        rw [hfurther, hext'] at hext
        cases hext
        cases hr : (encode T.signature [t]).2.toList with
        | nil => rw [hr] at hroots; cases hroots
        | cons r rest =>
          rw [hr] at hroots
          cases rest with
          | cons => have := mapM_length hroots; simp at this
          | nil =>
            simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def] at hroots
            cases hm : more[r.toNat]? with
            | none => simp [hm] at hroots
            | some m =>
              simp only [hm, Option.bind_some, Option.some.injEq, List.cons.injEq] at hroots
              have root : (encode T.signature [t]).2.getD 0 0 = r := by
                rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hr]
                rfl
              rw [root] at hfetch
              unfold TamarinAlgebra.Theory.Table.term at hfetch
              rw [← tsSize, fetch_place rfl moreSize (by rw [tsSize]; exact small)] at hfetch
              rw [hm] at hfetch
              cases hfetch
              rw [hroots.1, ← hy]
      · have e := denote_readback valid u1
        rw [toApi_nil_term] at e
        exact e
    · rw [gave] at hread
      simp [readTerm] at hread

end TamarinAlgebra.Api
