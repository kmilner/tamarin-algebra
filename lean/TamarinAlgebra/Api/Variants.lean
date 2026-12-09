import TamarinAlgebra.Api.Tables

/-! # Variants

`variants_correct_of` derives the statement of `variants` from what the
contract says of the exports it calls (`theoryMaudeVariants_correct`,
`theoryMaudeVariants_malformed`, and those of `reduce`), taken as hypotheses.
The export lists the substitutions of a complete family; `variants` adds the
values by reducing the query under each, and `variantReply_values` shows that
the family with those values is still a variant reply (the values of a reply
are determined modulo the axioms, `Variant.Reconstructible`). -/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting MaudeOperations

/-! ## Lists in correspondence -/

theorem aligned_length {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Aligned P xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [aligned_length h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem aligned_mem_left {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Aligned P xs ys → ∀ y ∈ ys, ∃ x ∈ xs, P x y
  | [], [], _, _, hy => (List.not_mem_nil hy).elim
  | x :: xs, y :: ys, ⟨hxy, h⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hxy⟩
    · obtain ⟨w, hw, p⟩ := aligned_mem_left h z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, p⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem aligned_mem_right {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Aligned P xs ys → ∀ x ∈ xs, ∃ y ∈ ys, P x y
  | [], [], _, _, hx => (List.not_mem_nil hx).elim
  | x :: xs, y :: ys, ⟨hxy, h⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨w, hw, p⟩ := aligned_mem_right h z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, p⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem aligned_zip3 {α β γ : Type} {P : α → β → Prop} {Q : γ → β → Prop} {W : α → γ → Prop}
    (hW : ∀ x y z, P x y → Q z y → W x z) :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, Aligned P xs ys → Aligned Q zs ys → Aligned W xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨p, hp⟩, ⟨q, hq⟩ => ⟨hW _ _ _ p q, aligned_zip3 hW hp hq⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim

/-! ## Values of variants -/

/-- A variant reply keeps its meaning when the values of each row are
replaced by other normal forms of its query instance. -/
theorem variantReply_values {s : Signature} {R : Root s} {q : List (TamarinAlgebra.Term s)}
    {rows rows' : List (Rewriting.Variant s)} (h : VariantReply R q [] rows)
    (al : Aligned (fun r r' => r'.subst = r.subst ∧
      Aligned (fun t u => NormalForm R (r.subst.apply t) u) q r'.values) rows rows') :
    VariantReply R q [] rows' := by
  -- the values of a row and of its replacement agree modulo the axioms
  have agree : ∀ r ∈ rows, ∀ r' : Rewriting.Variant s, r'.subst = r.subst →
      Aligned (fun t u => NormalForm R (r.subst.apply t) u) q r'.values → Aligned EquivB r'.values r.values :=
    fun r hr r' _ nf => h.reconstructible r hr r'.values nf
  refine ⟨⟨fun r' hr' => ?_, fun ρ normal values hv => ?_⟩, ?_, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, e, nf⟩ := aligned_mem_left al r' hr'
    exact ⟨e ▸ (h.complete.1 r hr).1, e ▸ nf⟩
  · obtain ⟨r, hr, δ, nδ, images, vals⟩ := h.complete.2 ρ normal values hv
    obtain ⟨r', hr', e, nf⟩ := aligned_mem_right al r hr
    refine ⟨r', hr', δ, nδ, fun v ov => e ▸ images v ov, ?_⟩
    exact aligned_zip3 (fun actual value value' p q => .trans p (.symm (q.subst δ.image)))
      vals (agree r hr r' e nf)
  · intro empty
    have := aligned_length al
    rw [empty] at this
    exact h.nonempty (List.eq_nil_of_length_eq_zero this)
  · obtain ⟨r, hr, e, _⟩ := aligned_mem_left al r' hr'
    have safe := h.safe r hr
    exact ⟨fun v ov => e ▸ safe.domain v ov, fun _ _ _ _ => .inr List.not_mem_nil,
      fun _ _ _ _ => .inr (List.not_mem_nil)⟩
  · obtain ⟨r, hr, e, nf⟩ := aligned_mem_left al r' hr'
    intro values hv
    have hv' : Aligned (fun t u => NormalForm R (r.subst.apply t) u) q values := e ▸ hv
    exact aligned_zip3 (fun x y z p q => .trans p (.symm q)) (h.reconstructible r hr values hv')
      (agree r hr r' e nf)

/-! ## Substitution -/

/-- Building an application commutes with a substitution of its children. -/
theorem sapp_subst {d : Dictionary} (ρ : Variable → TamarinAlgebra.Term (TableAmbient.sig d)) (k id : UInt64)
    (cs : List (TamarinAlgebra.Term (TableAmbient.sig d))) :
    SessionWire.app d k id (cs.map (TamarinAlgebra.Term.subst ρ)) =
      (SessionWire.app d k id cs).map (TamarinAlgebra.Term.subst ρ) := by
  unfold SessionWire.app
  by_cases free : (k == 2) = true
  · simp only [free, ↓reduceIte, Option.bind_eq_bind]
    cases SessionWire.symbol d.decls 2 id with
    | none => rfl
    | some f =>
      by_cases len : cs.length = d.sig.arity f
      · simp only [List.length_map, len, ↓reduceDIte, Option.bind_some, Option.pure_def, Option.map_some,
          Option.some.injEq, TamarinAlgebra.Term.subst]
        congr 1
        funext i
        simp
      · simp [len]
  · by_cases comm : (k == 3) = true
    · simp only [free, comm, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
      cases SessionWire.symbol d.decls 3 id with
      | none => rfl
      | some f =>
        match cs with
        | [] | [_] | _ :: _ :: _ :: _ => rfl
        | [l, r] => rfl
    · by_cases ac : (k == 4) = true
      · simp only [free, comm, ac, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
        cases SessionWire.symbol d.decls 4 id with
        | none => rfl
        | some f =>
          match cs with
          | [] | [_] => rfl
          | l :: r :: rs =>
            simp only [List.map_cons, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
              TamarinAlgebra.Term.subst]
            congr 1
            induction rs generalizing r with
            | nil => rfl
            | cons x xs ih => simp only [List.map_cons, ACRepresentation.fold, TamarinAlgebra.Term.subst, ih]
      · simp [free, comm, ac]

section
variable {S : TamarinAlgebra.Theory.Signature} {a : Subst} {ρ : Variable → TamarinAlgebra.Term (Sig S)}

mutual
/-- The denotation of a substitution instance is the instance of the
denotation. -/
theorem denote_subst (ha : ∀ v, denote S (a.image v) = some (ρ v)) :
    ∀ (t : Term) (y : TamarinAlgebra.Term (Sig S)), denote S t = some y → denote S (t.subst a) = some (y.subst ρ)
  | .var id s, y, h => by
    simp only [denote, Option.some.injEq] at h
    subst h
    exact ha ⟨id, s⟩
  | .name id s, y, h => by
    simp only [denote, Option.some.injEq] at h
    subst h
    rfl
  | .app f args, y, h => by
    obtain ⟨k, wid, ys, hc, hys, happ⟩ := denote_app h
    have hsub := denoteArgs_subst ha args ys hys
    simp only [Term.subst, denote, hc, hsub, Option.bind_eq_bind, Option.bind_some, sapp_subst, happ,
      Option.map_some]

theorem denoteArgs_subst (ha : ∀ v, denote S (a.image v) = some (ρ v)) :
    ∀ (ts : List Term) (ys : List (TamarinAlgebra.Term (Sig S))), denoteArgs S ts = some ys →
      denoteArgs S (Term.substArgs a ts) = some (ys.map (TamarinAlgebra.Term.subst ρ))
  | [], ys, h => by
    simp only [denoteArgs, Option.some.injEq] at h
    subst h
    rfl
  | t :: ts, ys, h => by
    obtain ⟨y, ys', rfl, hy, hys'⟩ := denoteArgs_cons h
    simp only [Term.substArgs, denoteArgs, denote_subst ha t y hy, denoteArgs_subst ha ts ys' hys',
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons]
end

end

/-! ## The calls of `variants` -/

theorem checkInput_some {T : TamarinAlgebra.Theory.Table} {extra : Array (Array UInt64)} {roots : Array UInt64}
    {family : Array (Array UInt64)} {d : Dictionary} {rs : Problem d.sig}
    {q : List (TamarinAlgebra.Term (TableAmbient.sig d))} {members : List (Substitution (TableAmbient.sig d))}
    (h : T.checkInput extra roots family = some ⟨d, rs, q, members⟩) :
    ∃ ts more, graph T.packet.ds T.packet.ns = some ⟨d, ts⟩ ∧ SessionWire.extend ts (T.further extra) = some more ∧
      (roots.map (T.term extra)).toList.mapM (fun id => SessionWire.fetch ts more id.toNat) = some q ∧
      (family.map (·.map (T.term extra))).toList.mapM
        (fun row => (SessionWire.pairs ts more row.toList).bind VariantCheckWire.assign) = some members := by
  unfold TamarinAlgebra.Theory.Table.checkInput at h
  split at h
  case isFalse => cases h
  unfold SessionVariantCheckWire.input at h
  cases hg : graph T.packet.ds T.packet.ns with
  | none => simp [hg] at h
  | some g =>
    obtain ⟨d', ts⟩ := g
    simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, more, hmore, q', hq', members', hm', same⟩ := h
    cases same
    exact ⟨ts, more, rfl, hmore, hq', hm'⟩

theorem checkInput_terms {S : TamarinAlgebra.Theory.Signature} {T : TamarinAlgebra.Theory.Table}
    {ts : List Term} {ys : List (TamarinAlgebra.Term (Sig S))} (hys : denoteArgs S ts = some ys)
    (enc : encodable S ts = true) (small : T.packet.ns.size + (encode S ts).1.size < UInt64.size)
    {rs : Problem (dictionary S).sig} {q : List (TamarinAlgebra.Term (Sig S))} {members : List (Substitution (Sig S))}
    (h : T.checkInput (encode S ts).1 (encode S ts).2 #[] = some ⟨dictionary S, rs, q, members⟩) :
    q = ys ∧ members = [] := by
  obtain ⟨base, more, hg, hext, hq, hm⟩ := checkInput_some h
  refine ⟨?_, by simpa using hm.symm⟩
  have size := graph_size hg
  obtain ⟨more', hext', moreSize, hroots⟩ := extend_decode base hys enc (by rw [size]; exact small)
  have hfurther : T.further (encode S ts).1 = TamarinAlgebra.Theory.moveRows base.size (encode S ts).1 := by
    rw [size]
    rfl
  rw [hfurther, hext'] at hext
  cases hext
  rw [Array.toList_map, List.mapM_map] at hq
  have fe : ((fun id : UInt64 => SessionWire.fetch base more id.toNat) ∘ T.term (encode S ts).1) =
      fun i => more[i.toNat]? := by
    funext i
    simp only [Function.comp, TamarinAlgebra.Theory.Table.term]
    rw [← size]
    exact fetch_place rfl moreSize (by rw [size]; exact small) i
  rw [fe, hroots] at hq
  exact (Option.some.inj hq).symm

theorem splitFamily_reply {more family : Array (Array UInt64)} {x : Array (Array UInt64) × Array (Array UInt64)}
    (h : splitFamily (#[#[1, more.size.toUInt64]] ++ more ++ family) = some x) : x = (more, family) := by
  unfold splitFamily at h
  simp only [Array.toList_append, List.cons_append, List.nil_append] at h
  split at h
  · rename_i cond
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    have small : more.size < UInt64.size := by
      have := cond.2
      simp only [List.length_append, Array.length_toList] at this
      omega
    have e : (#[1, more.size.toUInt64] : Array UInt64)[1]!.toNat = more.size := toNat_small small
    rw [e]
    simp
  · cases h

theorem splitFamily_gaveUp (r : UInt64) : splitFamily #[#[3, r]] = none := by
  simp [splitFamily]

/-! ## The calls of `variantsCheck` -/

theorem argRows_append (S : TamarinAlgebra.Theory.Signature) :
    ∀ (ts us : List Term) (R : Array (Array UInt64)) (roots : Array UInt64),
      Term.argRows S (ts ++ us) R roots =
        Term.argRows S us (Term.argRows S ts R roots).1 (Term.argRows S ts R roots).2
  | [], _, _, _ => rfl
  | t :: ts, us, R, roots => by
    simp only [List.cons_append, Term.argRows]
    exact argRows_append S ts us _ _

theorem argRows_roots_size (S : TamarinAlgebra.Theory.Signature) :
    ∀ (ts : List Term) (R : Array (Array UInt64)) (roots : Array UInt64),
      (Term.argRows S ts R roots).2.size = roots.size + ts.length
  | [], _, _ => by simp [Term.argRows]
  | t :: ts, R, roots => by
    simp only [Term.argRows, argRows_roots_size S ts, Array.size_push, List.length_cons]
    omega

/-- The roots of `ts ++ us` begin with those of `ts`, one for each term. -/
theorem encode_append_roots (S : TamarinAlgebra.Theory.Signature) (ts us : List Term) :
    ∃ cs, (encode S (ts ++ us)).2 = (encode S ts).2 ++ cs ∧ (encode S ts).2.size = ts.length := by
  obtain ⟨_, cs, h⟩ := argRows_prefix S us (encode S ts).1 (encode S ts).2
  refine ⟨cs, ?_, by simp [encode, argRows_roots_size]⟩
  simp only [encode]
  rw [argRows_append]
  exact congrArg Prod.snd h

theorem denoteArgs_append {S : TamarinAlgebra.Theory.Signature} {ts us : List Term}
    {ys zs : List (TamarinAlgebra.Term (Sig S))} (hys : denoteArgs S ts = some ys)
    (hzs : denoteArgs S us = some zs) : denoteArgs S (ts ++ us) = some (ys ++ zs) := by
  rw [denoteArgs_eq] at hys hzs ⊢
  simp [List.mapM_append, hys, hzs]

/-- The terms the variant check reads at the roots of the query, from rows
that encode the query followed by further terms, are the denotations of the
query. -/
theorem checkInput_query {S : TamarinAlgebra.Theory.Signature} {T : TamarinAlgebra.Theory.Table}
    {ts us : List Term} {ys zs : List (TamarinAlgebra.Term (Sig S))} (hys : denoteArgs S ts = some ys)
    (hzs : denoteArgs S us = some zs) (enc : encodable S (ts ++ us) = true)
    (small : T.packet.ns.size + (encode S (ts ++ us)).1.size < UInt64.size)
    {family : Array (Array UInt64)} {rs : Problem (dictionary S).sig} {q : List (TamarinAlgebra.Term (Sig S))}
    {members : List (Substitution (Sig S))}
    (h : T.checkInput (encode S (ts ++ us)).1 (encode S ts).2 family = some ⟨dictionary S, rs, q, members⟩) :
    q = ys := by
  obtain ⟨base, more, hg, hext, hq, _⟩ := checkInput_some h
  have size := graph_size hg
  obtain ⟨more', hext', moreSize, hroots⟩ := extend_decode base (denoteArgs_append hys hzs) enc
    (by rw [size]; exact small)
  have hfurther : T.further (encode S (ts ++ us)).1 =
      TamarinAlgebra.Theory.moveRows base.size (encode S (ts ++ us)).1 := by
    rw [size]
    rfl
  rw [hfurther, hext'] at hext
  cases hext
  rw [Array.toList_map, List.mapM_map] at hq
  have fe : ((fun id : UInt64 => SessionWire.fetch base more id.toNat) ∘ T.term (encode S (ts ++ us)).1) =
      fun i => more[i.toNat]? := by
    funext i
    simp only [Function.comp, TamarinAlgebra.Theory.Table.term]
    rw [← size]
    exact fetch_place rfl moreSize (by rw [size]; exact small) i
  rw [fe] at hq
  obtain ⟨cs, hcs, len⟩ := encode_append_roots S ts us
  rw [hcs, Array.toList_append, List.mapM_append, hq] at hroots
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at hroots
  obtain ⟨b, _, hb⟩ := hroots
  have lq : q.length = ys.length := by
    rw [← aligned_length (mapM_aligned hq), Array.length_toList, len, ← aligned_length (mapM_aligned
      ((denoteArgs_eq S ts).symm.trans hys))]
  exact (List.append_inj hb lq).1

theorem splitFamily_malformed : splitFamily #[#[0]] = none := by
  simp [splitFamily]

/-! ## The statement -/

theorem observed_keys {S : TamarinAlgebra.Theory.Signature} {ts : List Term} {q : List (TamarinAlgebra.Term (Sig S))}
    (hq : denoteArgs S ts = some q) (v : Variable) : Observed q v ↔ v ∈ (Term.varsArgs ts).eraseDups := by
  rw [List.mem_eraseDups, ← denoteArgs_occurs ts q hq v]
  rfl

section
variable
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
include sound certified malformed

/-- The values `variants` computes for one member of the family. -/
theorem member_values {T : Theory} {budget : Nat} (c : certify T budget = .accepted)
    {rs : Problem (dictionary T.signature).sig} (heq : T.equations = some (TableAmbient.liftRules rs))
    {ts : List Term} {q : List (TamarinAlgebra.Term T.Sig)} (hq : denoteArgs T.signature ts = some q)
    {σ : Substitution T.Sig} {r : Rewriting.Variant T.Sig}
    (agree : ∀ v, Observed q v → r.subst.image v = σ.image v)
    (domain : ∀ v, ¬ Observed q v → r.subst.image v = .var v) {fuel : Nat} {row : Variant}
    (hv : values T ts fuel ((Term.varsArgs ts).eraseDups.map fun v => (v, readback (σ.image v))) = some row) :
    ∃ r' : Rewriting.Variant T.Sig, T.DenotesVariant row r' ∧ r'.subst = r.subst ∧
      Aligned (fun t u => NormalForm (ruleRoot (TableAmbient.liftRules rs)) (r.subst.apply t) u) q r'.values := by
  obtain ⟨valid, _⟩ := table_certified sound c
  generalize ha : ((Term.varsArgs ts).eraseDups.map fun v => (v, readback (σ.image v))) = a at hv
  have den : T.Denotes a r.subst := by
    intro v
    rw [← ha]
    simp only [Subst.image, lookup_map]
    by_cases hv : v ∈ (Term.varsArgs ts).eraseDups
    · simp only [hv, ite_true, Option.getD_some, Theory.denote]
      rw [denote_readback valid, toApi_nil_term, agree v ((observed_keys hq v).mpr hv)]
    · simp only [hv, ite_false, Option.getD_none, Theory.denote]
      rw [domain v (fun o => hv ((observed_keys hq v).mp o))]
      rfl
  unfold values at hv
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hv
  obtain ⟨vs, hvs, rfl⟩ := hv
  have each : ∀ (ts : List Term) (q : List (TamarinAlgebra.Term T.Sig)) (vs : List Term),
      denoteArgs T.signature ts = some q →
      ts.mapM (fun t => match reduce T (t.subst a) fuel with
        | .answer u => some u
        | _ => none) = some vs →
      ∃ us, vs.mapM T.denote = some us ∧
        Aligned (fun t u => NormalForm (ruleRoot (TableAmbient.liftRules rs)) (r.subst.apply t) u) q us := by
    intro ts
    induction ts with
    | nil =>
      intro q vs hq hvs
      simp only [denoteArgs, Option.some.injEq] at hq
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
      subst hq hvs
      exact ⟨[], rfl, trivial⟩
    | cons t rest ih =>
      intro q vs hq hvs
      obtain ⟨y, q', rfl, hy, hq'⟩ := denoteArgs_cons hq
      have al := mapM_aligned hvs
      cases vs with
      | nil => exact al.elim
      | cons v vs' =>
        obtain ⟨hv, hrest⟩ := al
        obtain ⟨us, hus, alus⟩ := ih q' vs' hq' (aligned_mapM hrest)
        split at hv
        case h_2 => cases hv
        rename_i u hred
        simp only [Option.some.injEq] at hv
        subst hv
        obtain ⟨R, t'', u'', hR, ht, hu, reply⟩ := reduce_correct_of sound certified malformed c hred
        rw [heq] at hR
        cases hR
        have hsub := denote_subst den t y hy
        rw [Theory.denote, hsub] at ht
        cases ht
        refine ⟨u'' :: us, ?_, reply.normalForm, alus⟩
        simp only [List.mapM_cons, hu, hus, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  obtain ⟨us, hus, alus⟩ := each ts q vs hq hvs
  exact ⟨⟨r.subst, us⟩, ⟨den, hus⟩, rfl, alus⟩

/-- The rows `variants` computes for the members of the family. -/
theorem members_values {T : Theory} {budget : Nat} (c : certify T budget = .accepted)
    {rs : Problem (dictionary T.signature).sig} (heq : T.equations = some (TableAmbient.liftRules rs))
    {ts : List Term} {q : List (TamarinAlgebra.Term T.Sig)} (hq : denoteArgs T.signature ts = some q) {fuel : Nat} :
    ∀ (members : List (Substitution T.Sig)) (rows0 : List (Rewriting.Variant T.Sig)) (rowsT : List Variant),
      rows0.length = members.length →
      (∀ pair ∈ members.zip rows0, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v) →
      (∀ r ∈ rows0, ∀ v, ¬ Observed q v → r.subst.image v = .var v) →
      (members.map fun σ => (Term.varsArgs ts).eraseDups.map fun v => (v, readback (σ.image v))).mapM
        (values T ts fuel) = some rowsT →
      ∃ rows' : List (Rewriting.Variant T.Sig), Aligned T.DenotesVariant rowsT rows' ∧
        Aligned (fun r r' => r'.subst = r.subst ∧
          Aligned (fun t u => NormalForm (ruleRoot (TableAmbient.liftRules rs)) (r.subst.apply t) u) q r'.values)
          rows0 rows'
  | [], [], rowsT, _, _, _, h => by
    simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], trivial, trivial⟩
  | σ :: members, r :: rows0, rowsT, len, agree, domain, h => by
    have al := mapM_aligned h
    cases rowsT with
    | nil => exact al.elim
    | cons row rowsT =>
      obtain ⟨hrow, hrest⟩ := al
      obtain ⟨r', den, e, nf⟩ := member_values sound certified malformed c heq hq
        (fun v ov => agree (σ, r) List.mem_cons_self v ov) (domain r List.mem_cons_self) hrow
      obtain ⟨rows', den', al'⟩ := members_values c heq hq members rows0 rowsT
        (by simpa using len) (fun pair hp => agree pair (List.mem_cons_of_mem _ hp))
        (fun r hr => domain r (List.mem_cons_of_mem _ hr)) (aligned_mapM hrest)
      exact ⟨r' :: rows', ⟨den, den'⟩, ⟨⟨e, nf⟩, al'⟩⟩
  | [], _ :: _, _, len, _, _, _ => by simp at len
  | _ :: _, [], _, len, _, _, _ => by simp at len

/-- `variants`, from what the contract says of the exports it calls:
`theoryMaudeVariants_correct` and `theoryMaudeVariants_malformed` for the
family, those of `reduce` for the values. -/
theorem variants_correct_of
    (maude : ∀ {T : TamarinAlgebra.Theory.Table} {extra roots d rs q},
      T.checkInput extra roots #[] = some ⟨d, rs, q, []⟩ → ∀ ranks fuel module sides,
      (∃ r, Executable.theoryMaudeVariants never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module
        sides = #[#[3, r]]) ∨
      ∃ (more family : Array (Array UInt64)) (members : List (Substitution (TableAmbient.sig d))),
        Executable.theoryMaudeVariants never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module
            sides = #[#[1, more.size.toUInt64]] ++ more ++ family ∧
        T.checkInput (extra ++ more) roots family = some ⟨d, rs, q, members⟩ ∧
        (CanonicalPresentation (ruleRoot (TableAmbient.liftRules rs)) →
          ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
            rows.length = members.length ∧
            ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v))
    (maudeMalformed : ∀ {T : TamarinAlgebra.Theory.Table} {extra roots}, T.checkInput extra roots #[] = none →
      ∀ ranks fuel module sides,
      Executable.theoryMaudeVariants never T.flags T.free T.ac T.nodes T.rules extra roots ranks fuel module sides =
        #[#[0]])
    {T : Theory} {budget : Nat} {ts : List Term} {fuel : Nat} {rows : List Variant}
    (c : certify T budget = .accepted) (h : variants T ts fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' := by
  obtain ⟨_, _, _, rs, hin, heq, cert⟩ := table_certified sound c
  simp only [variants] at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isSome_iff_exists] at c1 c2
  obtain ⟨_, ys, hys⟩ := c1
  have hys' : denoteArgs T.signature ts = some ys := by rw [denoteArgs_eq]; exact hys
  simp only [Theory.callFits, Bool.and_eq_true, decide_eq_true_eq] at c2
  obtain ⟨⟨_, enc⟩, small⟩ := c2
  cases hci : T.table.checkInput (encode T.signature ts).1 (encode T.signature ts).2 #[] with
  | none =>
    rw [maudeMalformed hci, splitFamily_malformed] at h
    cases h
  | some r =>
    obtain ⟨d', rs', q, m⟩ := r
    have hin' := TamarinAlgebra.Theory.checkInput_table hci
    rw [hin] at hin'
    simp only [Option.some.injEq] at hin'
    cases hin'
    obtain ⟨rfl, rfl⟩ := checkInput_terms hys' enc small hci
    rcases maude hci (maudeRanks T.signature) (clamp fuel) T.table.packet.ns T.table.packet.es with
      ⟨r, gave⟩ | ⟨more, family, members, hrep, hci', fam⟩
    · rw [gave, splitFamily_gaveUp] at h
      cases h
    · rw [hrep] at h
      split at h
      case h_2 => cases h
      rename_i more' family' hsplit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (splitFamily_reply hsplit)
      unfold readMembers at h
      rw [hci'] at h
      simp only at h
      split at h
      case h_2 => cases h
      rename_i rowsT hrows
      simp only [Reply.answer.injEq] at h
      subst h
      obtain ⟨rows0, vr, len, agree⟩ := fam cert.2.1
      obtain ⟨rows', den, al⟩ := members_values sound certified malformed c heq hys' members rows0 rowsT len
        agree (fun r hr v ov => (vr.safe r hr).domain v ov) hrows
      exact ⟨_, _, rows', heq, hys, den, variantReply_values vr al⟩


/-- `variantsCheck`, from what the contract says of the exports it calls:
`theoryVariantCheck_certified` for the family, those of `certify` and `reduce`
for the table and the values. -/
theorem variantsCheck_correct_of
    (check : ∀ {T : TamarinAlgebra.Theory.Table} {extra roots family fuel work d rs q members budget},
      T.checkInput extra roots family = some ⟨d, rs, q, members⟩ →
      Executable.theoryCertify T.flags T.free T.ac T.nodes T.rules budget = .accepted →
      Executable.theoryVariantCheck never T.flags T.free T.ac T.nodes T.rules extra roots family fuel work =
        #[#[1]] →
      ∃ rows, VariantReply (ruleRoot (TableAmbient.liftRules rs)) q [] rows ∧
        rows.length = members.length ∧
        ∀ pair ∈ members.zip rows, ∀ v, Observed q v → pair.2.subst.image v = pair.1.image v)
    {T : Theory} {budget : Nat} {ts : List Term} {family : List Subst} {fuel : Nat} {rows : List Variant}
    (c : certify T budget = .accepted) (h : variantsCheck T ts family fuel = .answer rows) :
    ∃ R q rows', T.equations = some R ∧ ts.mapM T.denote = some q ∧ Aligned T.DenotesVariant rows rows' ∧
      VariantReply (ruleRoot R) q [] rows' := by
  obtain ⟨_, _, hit, rs, hin, heq, cert⟩ := table_certified sound c
  simp only [variantsCheck] at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isSome_iff_exists] at c1 c2
  obtain ⟨⟨_, ys, hys⟩, zs, hzs⟩ := c1
  have hys' : denoteArgs T.signature ts = some ys := by rw [denoteArgs_eq]; exact hys
  have hzs' : denoteArgs T.signature (familyTerms family) = some zs := by rw [denoteArgs_eq]; exact hzs
  simp only [Theory.callFits, Bool.and_eq_true, decide_eq_true_eq] at c2
  obtain ⟨⟨_, enc⟩, small⟩ := c2
  split at h
  case isFalse => cases h
  rename_i accepted
  have accepted := eq_of_beq accepted
  split at h
  case h_2 => cases h
  rename_i membersT hrm
  unfold readMembers at hrm
  split at hrm
  case h_2 => cases hrm
  rename_i d' rs' q members hci
  simp only [Option.some.injEq] at hrm
  subst hrm
  have hin' := TamarinAlgebra.Theory.checkInput_table hci
  rw [hin] at hin'
  simp only [Option.some.injEq] at hin'
  cases hin'
  obtain rfl := checkInput_query hys' hzs' enc small hci
  split at h
  case h_2 => cases h
  rename_i rowsT hrows
  simp only [Reply.answer.injEq] at h
  subst h
  obtain ⟨rows0, vr, len, agree⟩ := check hci hit accepted
  obtain ⟨rows', den, al⟩ := members_values sound certified malformed c heq hys' members rows0 rowsT len
    agree (fun r hr v ov => (vr.safe r hr).domain v ov) hrows
  exact ⟨_, _, rows', heq, hys, den, variantReply_values vr al⟩

end

end TamarinAlgebra.Api
