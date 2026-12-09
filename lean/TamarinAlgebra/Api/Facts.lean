import TamarinAlgebra.Api.Variants

/-! # When the operations answer

* `unify_malformed_iff`, `matchTerms_malformed_iff`, `reduce_malformed_iff`,
  `variants_malformed_iff`, `variantsCheck_malformed_iff`: `.malformed` is the
  reply exactly to an input that does not denote (a signature that is not
  valid, a term that does not denote, a rule with a name).
* `unify_unsatisfiable_of`: equations without a solution get the empty
  family, unless the encoding does not fit in words.
* `matchTerms_answers_of`: the matcher always answers, unless the encoding
  does not fit in words or the bindable variables cannot be told apart by
  identifier.
* `reduce_complete_of`: on a certified theory, `reduce` answers whenever its
  depth bounds every rewrite path from the term.
-/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting MaudeOperations

theorem unify_malformed_iff (T : Theory) (eqs : List (Term × Term)) :
    unify T eqs = .malformed ↔ (T.signature.valid && (T.problem eqs).isSome) = false := by
  unfold unify
  by_cases c : (T.signature.valid && (T.problem eqs).isSome) = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals exact fun h => nomatch h
  · simp only [Bool.not_eq_true] at c
    simp [c]

theorem matchTerms_malformed_iff (T : Theory) (eqs : List (Term × Term)) (bindable : List Variable) :
    matchTerms T eqs bindable = .malformed ↔ (T.signature.valid && (T.problem eqs).isSome) = false := by
  unfold matchTerms
  by_cases c : (T.signature.valid && (T.problem eqs).isSome) = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals exact fun h => nomatch h
  · simp only [Bool.not_eq_true] at c
    simp [c]

theorem reduce_malformed_iff (T : Theory) (t : Term) (fuel : Nat) :
    reduce T t fuel = .malformed ↔ (T.wellFormed && (T.denote t).isSome) = false := by
  unfold reduce
  by_cases c : (T.wellFormed && (T.denote t).isSome) = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals exact fun h => nomatch h
  · simp only [Bool.not_eq_true] at c
    simp [c]

theorem variants_malformed_iff (T : Theory) (ts : List Term) (fuel : Nat) :
    variants T ts fuel = .malformed ↔ (T.wellFormed && (ts.mapM T.denote).isSome) = false := by
  unfold variants
  by_cases c : (T.wellFormed && (ts.mapM T.denote).isSome) = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals exact fun h => nomatch h
  · simp only [Bool.not_eq_true] at c
    simp [c]

theorem variantsCheck_malformed_iff (T : Theory) (ts : List Term) (family : List Subst) (fuel : Nat) :
    variantsCheck T ts family fuel = .malformed ↔
      (T.wellFormed && (ts.mapM T.denote).isSome && ((familyTerms family).mapM T.denote).isSome) = false := by
  unfold variantsCheck
  by_cases c : (T.wellFormed && (ts.mapM T.denote).isSome && ((familyTerms family).mapM T.denote).isSome) = true
  · simp only [c, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_eq_false, iff_false]
    repeat' split
    all_goals exact fun h => nomatch h
  · simp only [Bool.not_eq_true] at c
    simp [c]

/-! ## Unification without solutions, matching, and reduction within the depth -/

theorem solves_api {ds : List Whole.Decl} {A : List (UInt64 × SortId)} {p : Problem (⟨ds, A⟩ : Dictionary).sig}
    {σ : Substitution (⟨ds, A⟩ : Dictionary).sig} (h : p.Solves σ) :
    ((toApi A).problem (SignatureExtension.query TableAmbient.atoms p)).Solves
      ((toApi A).subst (SignatureExtension.liftSubst TableAmbient.atoms σ)) := by
  intro e he
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he₁
  simp only [AtomMap.equation]
  rw [← AtomMap.apply_subst, ← AtomMap.apply_subst]
  apply AtomMap.equivB
  rw [SignatureExtension.embed_apply, SignatureExtension.embed_apply]
  exact SignatureExtension.embed_eq (h e₀ he₀)

theorem readFamily_some {d : Dictionary} {p : Problem d.sig} {reply : Array (Array UInt64)}
    {answers : List (Substitution d.sig)} (h : Packet.Decodes p reply answers) :
    ∃ typed, readFamily p reply = some typed := by
  obtain ⟨rows, shape, payload⟩ := h
  simp only [readFamily, shape, readArms_payload payload, Option.map_some]
  split
  · exact ⟨_, rfl⟩
  · rename_i no
    exact absurd rfl no

/-- Equations without a solution get the empty family, from what
`theoryUnify_unsatisfiable` says of the export. -/
theorem unify_unsatisfiable_of
    (unsat : ∀ {sig : TamarinAlgebra.Theory.Signature} {ns es d p}, sig.query ns es = some ⟨d, p⟩ →
      ¬ p.Satisfiable → Executable.theoryUnify never sig.flags sig.free sig.ac ns es = #[#[1]])
    {T : Theory} {eqs : List (Term × Term)} {P : Problem T.Sig} (valid : T.signature.valid = true)
    (hP : T.problem eqs = some P) (enc : encodable T.signature (sides eqs) = true) (unsolvable : ¬ P.Satisfiable) :
    unify T eqs = .answer [] := by
  obtain ⟨S, rules⟩ := T
  have hP' : Theory.problem ⟨S, []⟩ eqs = some P := hP
  obtain ⟨p, hq, hpP⟩ := query_decode valid hP' enc
  have np : ¬ p.Satisfiable := fun ⟨σ, hσ⟩ => unsolvable ⟨_, hpP ▸ solves_api hσ⟩
  have reply := unsat hq np
  simp only [unify, valid, hP, Option.isSome_some, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
    enc, hq, reply]
  simp [readFamily, readArms]

/-- The matcher answers every query that can be written, from what
`theoryMatch_correct` says of the export. -/
theorem matchTerms_answers_of
    (correct : ∀ {sig : TamarinAlgebra.Theory.Signature} {ns es d p} (ids : Array UInt64),
      sig.query ns es = some ⟨d, p⟩ →
      ∃ answers, Packet.Decodes p (Executable.theoryMatch sig.flags sig.free sig.ac ns es ids) answers ∧
        Matching.Complete p (TotalMatchWire.Bindable ids) answers)
    {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable} {P : Problem T.Sig} {ids : Array UInt64}
    (valid : T.signature.valid = true) (hP : T.problem eqs = some P) (enc : encodable T.signature (sides eqs) = true)
    (hids : bindableIds eqs bindable = some ids) : ∃ answers, matchTerms T eqs bindable = .answer answers := by
  obtain ⟨S, rules⟩ := T
  have hP' : Theory.problem ⟨S, []⟩ eqs = some P := hP
  obtain ⟨p, hq, _⟩ := query_decode valid hP' enc
  obtain ⟨answers, decodes, _⟩ := correct ids hq
  obtain ⟨typed, read⟩ := readFamily_some decodes
  refine ⟨typed, ?_⟩
  simp only [matchTerms, valid, hP, Option.isSome_some, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ite_false, enc, hids, hq, read]

/-- On a certified theory, `reduce` answers whenever its depth bounds every
rewrite path from the term, from what `theoryReduce_complete` says of the
export. -/
theorem reduce_complete_of
    (sound : ∀ {T : TamarinAlgebra.Theory.Table} {fuel : UInt64},
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules fuel = .accepted →
      ∃ d rs, T.input = some ⟨d, rs, []⟩ ∧ CertifiedTableWire.Certified rs)
    (complete : ∀ {T : TamarinAlgebra.Theory.Table} {extra root d rs t budget},
      T.reduceInput extra root = some ⟨d, rs, t⟩ →
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted → ∀ n : UInt64,
      CheckedReduction.Within (TableAmbient.liftRules rs) n.toNat t →
      SessionReductionWire.Answer d rs t (Executable.theoryReduce never T.flags T.free T.ac T.nodes T.rules extra root n))
    {T : Theory} {budget : Nat} {t : Term} {fuel : Nat} {y : TamarinAlgebra.Term T.Sig}
    (c : certify T budget = .accepted) (fits : T.callFits [t] = true) (hy : T.denote t = some y) :
    ∃ R, T.equations = some R ∧
      (CheckedReduction.Within R (clamp fuel).toNat y → ∃ u, reduce T t fuel = .answer u) := by
  obtain ⟨valid, _, hit, rs, hin, heq, _⟩ := table_certified sound c
  refine ⟨_, heq, fun within => ?_⟩
  have fits' := fits
  simp only [Theory.callFits, Bool.and_eq_true, decide_eq_true_eq] at fits'
  obtain ⟨⟨_, enc⟩, small⟩ := fits'
  have hys : denoteArgs T.signature [t] = some [y] := by
    simp only [denoteArgs, Theory.denote] at hy ⊢
    simp [hy]
  -- the call decodes
  have hin' := hin
  unfold TamarinAlgebra.Theory.Table.input at hin'
  split at hin'
  case isFalse => cases hin'
  rename_i tvalid
  obtain ⟨ts, hg, hes⟩ := tableWire_some hin'
  have tsSize := graph_size hg
  obtain ⟨more, hext, moreSize, hroots⟩ := extend_decode ts hys enc (by rw [tsSize]; exact small)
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
    simp only [hm, Option.bind_some, Option.some.injEq, List.cons.injEq, and_true] at hroots
    subst hroots
    have root : (encode T.signature [t]).2.getD 0 0 = r := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hr]
      rfl
    have hred : T.table.reduceInput (encode T.signature [t]).1 ((encode T.signature [t]).2.getD 0 0) =
        some ⟨dictionary T.signature, rs, m⟩ := by
      unfold TamarinAlgebra.Theory.Table.reduceInput SessionReductionWire.input
      have hfurther : T.table.further (encode T.signature [t]).1 =
          TamarinAlgebra.Theory.moveRows ts.size (encode T.signature [t]).1 := by
        rw [tsSize]
        rfl
      have hfetch : SessionWire.fetch ts more
          (T.table.term (encode T.signature [t]).1 ((encode T.signature [t]).2.getD 0 0)).toNat = some m := by
        unfold TamarinAlgebra.Theory.Table.term
        rw [root, ← tsSize, fetch_place rfl moreSize (by rw [tsSize]; exact small), hm]
      simp only [tvalid, ite_true, hg, hes, hfurther, hext, hfetch, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
    obtain ⟨u1, dec, _⟩ := complete hred hit (clamp fuel) within
    refine ⟨readback u1, ?_⟩
    have wf : T.wellFormed = true := (certify_accepted.mp c).1
    simp only [reduce, wf, hy, Option.isSome_some, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false,
      fits, readTerm_decodes dec]

end TamarinAlgebra.Api
