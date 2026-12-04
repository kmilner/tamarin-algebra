import TamarinAlgebra.Api.Rows

/-! # Unification and matching

`unify_correct_of` and `matchTerms_correct_of` derive the statements of the
typed operations from the statements of the exports they call
(`theoryUnify_ambient`, `theoryMatch_ambient` of the contract), which they
take as hypotheses: `TamarinAlgebra/Contract.lean` supplies them. What is
proved here is that the query the export decodes is the denotation of the
user's equations with the names of the query made ambient, that the answers
the export's reply decodes to are the denotations of the typed answers, and
that complete sets carry over from the names of the query to every name
(`AtomMap.completeSet`, `AtomMap.matching`). -/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting

/-! ## Names made ambient, and back -/

section
variable {ds : List Whole.Decl}

/-- The ambient name `(n, k)` as a name of the packet when the packet has a
name `(u, k)` with `u.toNat = n`. -/
noncomputable def fromApiName (A : List (UInt64 × SortId)) (a : Nat × SortId) :
    Sum {a : UInt64 × SortId // a ∈ A} (Nat × SortId) :=
  if h : ∃ u, (u, a.2) ∈ A ∧ u.toNat = a.1 then .inl ⟨(h.choose, a.2), h.choose_spec.1⟩ else .inr a

theorem fromApiName_sort (A : List (UInt64 × SortId)) (a : Nat × SortId) :
    Sum.elim (fun a => a.val.2) Prod.snd (fromApiName A a) = a.2 := by
  unfold fromApiName
  split <;> rfl

noncomputable def fromApi (A : List (UInt64 × SortId)) : AtomMap ds [] A where
  map := Sum.elim (fun a => (List.not_mem_nil a.property).elim) (fromApiName A)
  sort
    | .inl a => (List.not_mem_nil a.property).elim
    | .inr a => fromApiName_sort A a

theorem toApi_fromApi (A : List (UInt64 × SortId)) (b : (Amb ds []).Atom) :
    (toApi (ds := ds) A).map ((fromApi A).map b) = b := by
  rcases b with a | ⟨n, k⟩
  · exact (List.not_mem_nil a.property).elim
  · show (toApi (ds := ds) A).map (fromApiName A (n, k)) = _
    unfold fromApiName
    split
    · rename_i h
      show Sum.inr (h.choose.toNat, k) = _
      rw [h.choose_spec.2]
    · rfl

theorem fromApiName_name (A : List (UInt64 × SortId)) (u : UInt64) (k : SortId) (mem : (u, k) ∈ A) :
    fromApiName A (u.toNat, k) = .inl ⟨(u, k), mem⟩ := by
  have h : ∃ w, (w, k) ∈ A ∧ w.toNat = u.toNat := ⟨u, mem, rfl⟩
  have e : h.choose = u := UInt64.toNat_inj.mp h.choose_spec.2
  unfold fromApiName
  simp only [h, ↓reduceDIte]
  congr 1
  exact Subtype.ext (Prod.ext e rfl)

theorem fromApi_inr (A : List (UInt64 × SortId)) (a : Nat × SortId) :
    (fromApi (ds := ds) A).map (.inr a) = fromApiName A a := rfl

theorem toApi_inl (A : List (UInt64 × SortId)) (a : {a : UInt64 × SortId // a ∈ A}) :
    (toApi (ds := ds) A).map (.inl a) = .inr (a.val.1.toNat, a.val.2) := rfl

theorem fromApi_lift (A : List (UInt64 × SortId)) (x : TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig) :
    (fromApi A).term ((toApi A).term (TableAmbient.liftTerm x)) = TableAmbient.liftTerm x := by
  induction x with
  | var => rfl
  | atom a =>
    obtain ⟨⟨u, k⟩, mem⟩ := a
    simp only [TableAmbient.liftTerm, SignatureExtension.embed, AtomMap.term]
    rw [toApi_inl, fromApi_inr, fromApiName_name A u k mem]
  | free f args ih =>
    show TamarinAlgebra.Term.free (sig := Amb ds A) (.inl f)
        (fun i => (fromApi A).term ((toApi A).term (TableAmbient.liftTerm (args i)))) =
      TamarinAlgebra.Term.free (sig := Amb ds A) (Sum.inl f) (fun i => TableAmbient.liftTerm (args i))
    exact congrArg (TamarinAlgebra.Term.free (sig := Amb ds A) (Sum.inl f)) (funext ih)
  | comm f a b ia ib =>
    show TamarinAlgebra.Term.comm (sig := Amb ds A) (.inl f)
        ((fromApi A).term ((toApi A).term (TableAmbient.liftTerm a)))
        ((fromApi A).term ((toApi A).term (TableAmbient.liftTerm b))) =
      TamarinAlgebra.Term.comm (sig := Amb ds A) (Sum.inl f) (TableAmbient.liftTerm a) (TableAmbient.liftTerm b)
    rw [ia, ib]
  | ac f a b ia ib =>
    show TamarinAlgebra.Term.ac (sig := Amb ds A) (.inl f)
        ((fromApi A).term ((toApi A).term (TableAmbient.liftTerm a)))
        ((fromApi A).term ((toApi A).term (TableAmbient.liftTerm b))) =
      TamarinAlgebra.Term.ac (sig := Amb ds A) (Sum.inl f) (TableAmbient.liftTerm a) (TableAmbient.liftTerm b)
    rw [ia, ib]

end

theorem embed_occurs {s : Signature} (x : Signature) (t : TamarinAlgebra.Term s) (v : Variable) :
    (SignatureExtension.embed x t).Occurs v ↔ t.Occurs v := by
  induction t with
  | var => exact Iff.rfl
  | atom => exact Iff.rfl
  | free f args ih => exact exists_congr fun i => ih i
  | comm f a b ia ib => exact or_congr ia ib
  | ac f a b ia ib => exact or_congr ia ib

theorem embed_eq_var {s x : Signature} {t : TamarinAlgebra.Term s} {v : Variable}
    (h : SignatureExtension.embed x t = .var v) : t = .var v := by
  cases t with
  | var w => cases h; rfl
  | atom => cases h
  | free => cases h
  | comm => cases h
  | ac => cases h

theorem query_occurs {s : Signature} (x : Signature) (p : Problem s) (v : Variable) :
    (SignatureExtension.query x p).Occurs v ↔ p.Occurs v := by
  simp only [Problem.Occurs, SignatureExtension.query, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
    exact ⟨e, he, by simpa only [embed_occurs] using h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa only [embed_occurs] using h⟩

theorem query_observed {s : Signature} (x : Signature) (p : Problem s) (v : Variable) :
    Matching.Observed (SignatureExtension.query x p) v ↔ Matching.Observed p v := by
  simp only [Matching.Observed, SignatureExtension.query, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h⟩
    exact ⟨e, he, by simpa only [embed_occurs] using h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa only [embed_occurs] using h⟩

/-! ## Equations as pairs of terms -/

/-- Consecutive terms as equations. -/
def pairUp {s : Signature} : List (TamarinAlgebra.Term s) → Option (Problem s)
  | [] => some []
  | [_] => none
  | a :: b :: rest => (pairUp rest).map (⟨a, b⟩ :: ·)

theorem equations_eq {s : Signature} (ts : Array (TamarinAlgebra.Term s)) :
    ∀ (rs : List UInt64) (xs : List (TamarinAlgebra.Term s)), rs.mapM (fun i => ts[i.toNat]?) = some xs →
      equations ts rs = pairUp xs
  | [], xs, h => by simp at h; subst h; rfl
  | [i], xs, h => by
    cases hi : ts[i.toNat]? with
    | none => simp [hi] at h
    | some a => simp [hi] at h; subst h; rfl
  | i :: j :: rest, xs, h => by
    cases hi : ts[i.toNat]? with
    | none => simp [hi] at h
    | some a =>
      cases hj : ts[j.toNat]? with
      | none => simp [hi, hj] at h
      | some b =>
        cases hr : rest.mapM (fun i => ts[i.toNat]?) with
        | none => simp [hi, hj, hr] at h
        | some xs' =>
          simp only [List.mapM_cons, hi, hj, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          simp only [equations, hi, hj, equations_eq ts rest xs' hr, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, pairUp]
          cases pairUp xs' <;> rfl

theorem mapM_aligned {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → Aligned (fun x y => f x = some y) xs ys
  | [], ys, h => by simp at h; subst h; trivial
  | x :: xs, ys, h => by
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at h
      | some ys' =>
        simp only [List.mapM_cons, hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact ⟨hx, mapM_aligned hr⟩

theorem aligned_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, Aligned (fun x y => f x = some y) xs ys → xs.mapM f = some ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, ⟨hx, hr⟩ => by
    simp only [List.mapM_cons, hx, aligned_mapM hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem equation_some {T : Theory} {e : Term × Term} {E : Equation T.Sig}
    (h : (do return ⟨← T.denote e.1, ← T.denote e.2⟩ : Option (Equation T.Sig)) = some E) :
    T.denote e.1 = some E.lhs ∧ T.denote e.2 = some E.rhs := by
  cases hl : T.denote e.1 with
  | none => simp [hl] at h
  | some l =>
    cases hr : T.denote e.2 with
    | none => simp [hl, hr] at h
    | some r =>
      simp only [hl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

theorem problem_sides {T : Theory} {eqs : List (Term × Term)} {P : Problem T.Sig}
    (h : T.problem eqs = some P) : ∃ ys, denoteArgs T.signature (sides eqs) = some ys ∧ pairUp ys = some P := by
  have al := mapM_aligned h
  clear h
  induction eqs generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons => exact al.elim
  | cons e eqs ih =>
    cases P with
    | nil => exact al.elim
    | cons E P =>
      obtain ⟨he, hr⟩ := al
      obtain ⟨hl, hrr⟩ := equation_some he
      obtain ⟨ys, hys, hpair⟩ := ih hr
      refine ⟨E.lhs :: E.rhs :: ys, ?_, by simp [pairUp, hpair]⟩
      have : sides (e :: eqs) = e.1 :: e.2 :: sides eqs := rfl
      rw [this]
      simp only [denoteArgs, Theory.denote] at hl hrr hys ⊢
      simp only [hl, hrr, hys, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem pairUp_api {ds : List Whole.Decl} {A : List (UInt64 × SortId)} :
    ∀ {xs : List (TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig)} {ys : List (TamarinAlgebra.Term (Amb ds []))}
      {P : Problem (Amb ds [])}, Aligned (fun x y => api x = y) xs ys → pairUp ys = some P →
      ∃ p, pairUp xs = some p ∧ (toApi A).problem (SignatureExtension.query TableAmbient.atoms p) = P
  | [], [], P, _, h => by
    simp only [pairUp, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | [_], [_], _, _, h => by simp [pairUp] at h
  | a :: b :: xs, c :: e :: ys, P, ⟨ha, hb, hr⟩, h => by
    cases hy : pairUp ys with
    | none => simp [pairUp, hy] at h
    | some P' =>
      simp only [pairUp, hy, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨p, hp, hP⟩ := pairUp_api hr hy
      refine ⟨⟨a, b⟩ :: p, by simp [pairUp, hp], ?_⟩
      rw [← hP, ← ha, ← hb]
      rfl
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | [_], _ :: _ :: _, _, ⟨_, h⟩, _ => h.elim
  | _ :: _ :: _, [_], _, ⟨_, h⟩, _ => h.elim

/-- The query of encoded equations decodes to their denotation, names made
ambient. -/
theorem query_decode {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {eqs : List (Term × Term)}
    {P : Problem (Sig S)} (hP : Theory.problem ⟨S, []⟩ eqs = some P) (enc : encodable S (sides eqs) = true) :
    ∃ p, S.query (encode S (sides eqs)).1 (encode S (sides eqs)).2 =
        some ⟨⟨S.symbols, atomsOf (encode S (sides eqs)).1⟩, p⟩ ∧
      (toApi _).problem (SignatureExtension.query TableAmbient.atoms p) = P := by
  obtain ⟨ys, hys, hpair⟩ := problem_sides (T := ⟨S, []⟩) hP
  obtain ⟨bs, xs, hg, hxs, rxs⟩ := graph_decode valid hys enc
  obtain ⟨p, hp, hpP⟩ := pairUp_api rxs hpair
  refine ⟨p, ?_, hpP⟩
  simp only [TamarinAlgebra.Theory.Signature.query, valid, ite_true, TotalUnifyWire.input, hg,
    Option.bind_eq_bind, Option.bind_some, equations_eq bs _ xs hxs, hp, Option.pure_def]

/-! ## Reading the family -/

theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at h
      | some ys' =>
        simp only [List.mapM_cons, hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [mapM_length hr]

theorem readArms_payload {d : Dictionary} {vs : List Variable} {rows : List (Array UInt64)}
    {answers : List (Substitution d.sig)} (h : Packet.Payload d vs rows answers) :
    readArms d vs.length rows = some (answers.map fun σ => vs.map fun v => (v, σ.image v)) := by
  induction h with
  | nil => simp [readArms]
  | @cons bindings rest σ answers hb _ ih =>
    have len : bindings.length = vs.length := by
      have := mapM_length hb
      simpa using this.symm
    rw [readArms.eq_def]
    simp [List.take_left' len, List.drop_left' len, hb, ih]

theorem lookup_map (vs : List Variable) (F : Variable → Term) (v : Variable) :
    (vs.map fun w => (w, F w)).lookup v = if v ∈ vs then some (F v) else none := by
  induction vs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.lookup_cons, List.mem_cons, ih]
    by_cases e : v = w
    · subst e
      simp
    · have : (v == w) = false := by simp [e]
      simp [this, e]

theorem mem_vars_iff {s : Signature} (p : Problem s) (v : Variable) :
    v ∈ p.variables.eraseDups ↔ p.Occurs v := by
  rw [List.mem_eraseDups]
  simp only [Problem.variables, List.mem_flatMap, List.mem_append, Term.mem_variables, Problem.Occurs]

/-- An answer of the export, written as bindings and read back, denotes the
answer with its names made ambient. -/
theorem denotes_readback {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {A : List (UInt64 × SortId)}
    {p : Problem (⟨S.symbols, A⟩ : Dictionary).sig} (σ : Substitution (⟨S.symbols, A⟩ : Dictionary).sig)
    (domain : DomainRestricted p σ) :
    Theory.Denotes ⟨S, []⟩ (p.variables.eraseDups.map fun v => (v, readback (TableAmbient.liftTerm (σ.image v))))
      ((toApi A).subst (SignatureExtension.liftSubst TableAmbient.atoms σ)) := by
  intro v
  simp only [Subst.image, lookup_map]
  by_cases hv : v ∈ p.variables.eraseDups
  · simp only [hv, ite_true, Option.getD_some, Theory.denote]
    exact denote_readback valid _
  · simp only [hv, ite_false, Option.getD_none, Theory.denote]
    have e := domain v (fun o => hv ((mem_vars_iff p v).mpr o))
    show some (.var ⟨v.id, v.sort⟩) = some ((toApi A).term (TableAmbient.liftTerm (σ.image v)))
    rw [e]
    rfl

theorem readFamily_decodes {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {A : List (UInt64 × SortId)}
    {p : Problem (⟨S.symbols, A⟩ : Dictionary).sig} {reply : Array (Array UInt64)}
    {answers : List (Substitution (⟨S.symbols, A⟩ : Dictionary).sig)} (decodes : Packet.Decodes p reply answers)
    (domain : ∀ σ ∈ answers, DomainRestricted p σ) {typed : List Subst} (read : readFamily p reply = some typed) :
    Aligned (Theory.Denotes ⟨S, []⟩) typed
      ((answers.map (SignatureExtension.liftSubst TableAmbient.atoms)).map (toApi A).subst) := by
  obtain ⟨rows, shape, payload⟩ := decodes
  simp only [readFamily, shape, readArms_payload payload, Option.map_some] at read
  split at read
  case isFalse => cases read
  simp only [Option.some.injEq] at read
  subst read
  clear shape payload
  induction answers with
  | nil => trivial
  | cons σ rest ih =>
    simp only [List.map_cons]
    refine ⟨?_, ?_⟩
    · rw [List.map_map]
      exact denotes_readback valid σ (domain σ List.mem_cons_self)
    exact (
      ih (fun τ hτ => domain τ (List.mem_cons_of_mem _ hτ)))

/-! ## The statements -/

theorem readFamily_answered {d : Dictionary} {p : Problem d.sig} {reply : Array (Array UInt64)} {typed : List Subst}
    (read : readFamily p reply = some typed) : reply ≠ #[#[0]] := by
  rintro rfl
  simp [readFamily] at read

/-- `unify`, from what `theoryUnify_ambient` says of the export it calls. -/
theorem unify_correct_of
    (ambient : ∀ {sig : TamarinAlgebra.Theory.Signature} {ns es d p}, sig.query ns es = some ⟨d, p⟩ →
      Executable.theoryUnify never sig.flags sig.free sig.ac ns es ≠ #[#[0]] →
      ∃ answers, Packet.Decodes p (Executable.theoryUnify never sig.flags sig.free sig.ac ns es) answers ∧
        ∀ extra : Signature, (Outcome.complete (answers.map (SignatureExtension.liftSubst extra))).CorrectIn
          (SignatureExtension.query extra p) [])
    {T : Theory} {eqs : List (Term × Term)} {answers : List Subst} (h : unify T eqs = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧ CompleteSet p σs ∧
      ∀ σ ∈ σs, DomainRestricted p σ := by
  obtain ⟨S, rules⟩ := T
  simp only [unify] at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isSome_iff_exists] at c1 c2
  obtain ⟨valid, P, hP⟩ := c1
  have hP' : Theory.problem ⟨S, []⟩ eqs = some P := hP
  obtain ⟨p, hq, hpP⟩ := query_decode valid hP' c2
  rw [hq] at h
  simp only at h
  split at h
  · rename_i typed read
    cases h
    obtain ⟨raw, decodes, correct⟩ := ambient hq (readFamily_answered read)
    have ok := correct TableAmbient.atoms
    refine ⟨P, _, hP, readFamily_decodes valid decodes (fun σ hσ => ?_) read, ?_, ?_⟩
    · have := ok.domain _ (List.mem_map_of_mem hσ)
      intro v hv
      have e := this v (fun o => hv ((query_occurs _ p v).mp o))
      exact (embed_eq_var e)
    · rw [← hpP]
      exact AtomMap.completeSet _ (fromApi _) (toApi_fromApi _)
        (fun e he => by
          obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
          exact ⟨fromApi_lift _ e₀.lhs, fromApi_lift _ e₀.rhs⟩) ok.mathematical
    · intro σ hσ
      obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.mp hσ
      rw [← hpP]
      exact AtomMap.domainRestricted _ (ok.domain σ₀ hσ₀)
  · cases h

/-! ## Variables -/

theorem fold_occurs {s : Signature} (f : s.ACSym) (w : Variable) :
    ∀ (a : TamarinAlgebra.Term s) (as : List (TamarinAlgebra.Term s)),
      (ACRepresentation.fold f a as).Occurs w ↔ a.Occurs w ∨ ∃ c ∈ as, c.Occurs w
  | a, [] => by simp [ACRepresentation.fold]
  | a, b :: bs => by
    simp only [ACRepresentation.fold, TamarinAlgebra.Term.Occurs, fold_occurs f w b bs, List.mem_cons,
      exists_eq_or_imp]

/-- The variables of an application are those of its arguments. -/
theorem sapp_occurs {d : Dictionary} {k id : UInt64} {cs : List (TamarinAlgebra.Term (TableAmbient.sig d))}
    {t : TamarinAlgebra.Term (TableAmbient.sig d)} (h : SessionWire.app d k id cs = some t) (w : Variable) :
    t.Occurs w ↔ ∃ c ∈ cs, c.Occurs w := by
  unfold SessionWire.app at h
  by_cases k2 : (k == 2) = true
  · simp only [k2, ite_true, Option.bind_eq_bind] at h
    cases hs : SessionWire.symbol d.decls 2 id with
    | none => simp [hs] at h
    | some f =>
      simp only [hs, Option.bind_some] at h
      split at h
      · rename_i len
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        constructor
        · rintro ⟨i, occ⟩
          exact ⟨_, List.get_mem _ _, occ⟩
        · rintro ⟨c, mem, occ⟩
          obtain ⟨n, rfl⟩ := List.mem_iff_get.mp mem
          exact ⟨⟨n.val, Nat.lt_of_lt_of_eq n.isLt len⟩, occ⟩
      · cases h
  · by_cases k3 : (k == 3) = true
    · simp only [k2, k3, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind] at h
      cases hs : SessionWire.symbol d.decls 3 id with
      | none => simp [hs] at h
      | some f =>
        simp only [hs, Option.bind_some] at h
        match cs, h with
        | [l, r], h =>
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          simp [TamarinAlgebra.Term.Occurs]
    · by_cases k4 : (k == 4) = true
      · simp only [k2, k3, k4, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind] at h
        cases hs : SessionWire.symbol d.decls 4 id with
        | none => simp [hs] at h
        | some f =>
          simp only [hs, Option.bind_some] at h
          match cs, h with
          | l :: r :: rs, h =>
            simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            simp only [TamarinAlgebra.Term.Occurs, fold_occurs, List.mem_cons, exists_eq_or_imp]
      · simp [k2, k3, k4] at h

mutual
/-- The variables of a denotation are the variables of the term. -/
theorem denote_occurs {S : TamarinAlgebra.Theory.Signature} :
    ∀ (t : Term) (y : TamarinAlgebra.Term (Sig S)), denote S t = some y → ∀ v, (y.Occurs v ↔ v ∈ t.vars)
  | .var id s, y, h, v => by
    simp only [denote, Option.some.injEq] at h
    subst h
    simp [TamarinAlgebra.Term.Occurs, Term.vars]
  | .name id s, y, h, v => by
    simp only [denote, Option.some.injEq] at h
    subst h
    simp [TamarinAlgebra.Term.Occurs, Term.vars]
  | .app f args, y, h, v => by
    obtain ⟨k, wid, ys, _, hys, happ⟩ := denote_app h
    rw [sapp_occurs happ v, Term.vars]
    exact denoteArgs_occurs args ys hys v

theorem denoteArgs_occurs {S : TamarinAlgebra.Theory.Signature} :
    ∀ (ts : List Term) (ys : List (TamarinAlgebra.Term (Sig S))), denoteArgs S ts = some ys →
      ∀ v, ((∃ c ∈ ys, c.Occurs v) ↔ v ∈ Term.varsArgs ts)
  | [], ys, h, v => by
    simp only [denoteArgs, Option.some.injEq] at h
    subst h
    simp [Term.varsArgs]
  | t :: ts, ys, h, v => by
    obtain ⟨y, ys', rfl, hy, hys'⟩ := denoteArgs_cons h
    simp only [List.mem_cons, exists_eq_or_imp, Term.varsArgs, List.mem_append]
    rw [denote_occurs t y hy v, denoteArgs_occurs ts ys' hys' v]
end

mutual
theorem fits_vars : ∀ (t : Term), t.fits = true → ∀ v ∈ t.vars, v.id < UInt64.size
  | .var id s, h, v, hv => by
    simp only [Term.fits, decide_eq_true_eq] at h
    simp only [Term.vars, List.mem_singleton] at hv
    subst hv
    exact h
  | .name .., _, v, hv => by simp [Term.vars] at hv
  | .app _ args, h, v, hv => fitsArgs_vars args h v hv

theorem fitsArgs_vars : ∀ (ts : List Term), Term.fitsArgs ts = true → ∀ v ∈ Term.varsArgs ts, v.id < UInt64.size
  | [], _, v, hv => by simp [Term.varsArgs] at hv
  | t :: ts, h, v, hv => by
    simp only [Term.fitsArgs, Bool.and_eq_true] at h
    simp only [Term.varsArgs, List.mem_append] at hv
    rcases hv with hv | hv
    · exact fits_vars t h.1 v hv
    · exact fitsArgs_vars ts h.2 v hv
end

theorem fitsArgs_append : ∀ (xs ys : List Term),
    Term.fitsArgs (xs ++ ys) = (Term.fitsArgs xs && Term.fitsArgs ys)
  | [], ys => by simp [Term.fitsArgs]
  | x :: xs, ys => by simp [Term.fitsArgs, fitsArgs_append xs ys, Bool.and_assoc]

/-- The variables of the patterns of a problem. -/
theorem observed_iff {T : Theory} {eqs : List (Term × Term)} {P : Problem T.Sig} (h : T.problem eqs = some P)
    (v : Variable) : Matching.Observed P v ↔ v ∈ eqs.flatMap fun e => e.1.vars := by
  have al := mapM_aligned h
  clear h
  rw [List.mem_flatMap]
  unfold Matching.Observed
  induction eqs generalizing P with
  | nil =>
    cases P with
    | nil => simp
    | cons => exact al.elim
  | cons e eqs ih =>
    cases P with
    | nil => exact al.elim
    | cons E P =>
      obtain ⟨he, hr⟩ := al
      obtain ⟨hl, _⟩ := equation_some he
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      exact or_congr (denote_occurs _ _ hl v) (ih hr)

theorem pattern_fits {eqs : List (Term × Term)} (h : Term.fitsArgs (sides eqs) = true) :
    ∀ v ∈ eqs.flatMap (fun e => e.1.vars), v.id < UInt64.size := by
  induction eqs with
  | nil => simp
  | cons e eqs ih =>
    have : sides (e :: eqs) = [e.1, e.2] ++ sides eqs := rfl
    rw [this, fitsArgs_append] at h
    simp only [Term.fitsArgs, Bool.and_true, Bool.and_eq_true] at h
    intro v hv
    simp only [List.flatMap_cons, List.mem_append] at hv
    rcases hv with hv | hv
    · exact fits_vars _ h.1.1 v hv
    · exact ih h.2 v hv

/-- The identifiers the matcher receives say which observed variables may be
bound. -/
theorem bindableIds_spec {eqs : List (Term × Term)} {bindable : List Variable} {ids : Array UInt64}
    (h : bindableIds eqs bindable = some ids) (fits : ∀ v ∈ eqs.flatMap (fun e => e.1.vars), v.id < UInt64.size)
    (v : Variable) (hv : v ∈ eqs.flatMap fun e => e.1.vars) :
    TotalMatchWire.Bindable ids v ↔ v ∈ bindable := by
  unfold bindableIds at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i check
  simp only [Option.some.injEq] at h
  subst h
  have hv' : v ∈ (eqs.flatMap fun e => e.1.vars).eraseDups := List.mem_eraseDups.mpr hv
  simp only [TotalMatchWire.Bindable, List.mem_toArray, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, wb⟩, rfl⟩, e⟩
    have wfits := fits w (List.mem_eraseDups.mp hw)
    rw [toNat_small wfits] at e
    have := List.all_eq_true.mp (List.all_eq_true.mp check v hv') w hw
    simp only [wb, decide_true, e, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at this
    exact this
  · intro vb
    exact ⟨_, ⟨v, ⟨hv', vb⟩, rfl⟩, toNat_small (fits v hv)⟩

theorem complete_congr {s : Signature} {p : Problem s} {B B' : Variable → Prop}
    (h : ∀ v, Matching.Observed p v → (B v ↔ B' v)) {σs : List (Substitution s)}
    (c : Matching.Complete p B σs) : Matching.Complete p B' σs := by
  constructor
  · intro σ hσ
    obtain ⟨m, sc⟩ := c.sound σ hσ
    exact ⟨m, fun v hv => sc v (fun o => hv ⟨o.1, (h v o.1).mp o.2⟩)⟩
  · intro ρ m sc
    exact c.covers ρ m (fun v hv => sc v (fun o => hv ⟨o.1, (h v o.1).mpr o.2⟩))

/-- `matchTerms`, from what `theoryMatch_ambient` says of the export it calls. -/
theorem matchTerms_correct_of
    (ambient : ∀ {sig : TamarinAlgebra.Theory.Signature} {ns es d p} (ids : Array UInt64),
      sig.query ns es = some ⟨d, p⟩ →
      ∃ answers, Packet.Decodes p (Executable.theoryMatch sig.flags sig.free sig.ac ns es ids) answers ∧
        ∀ extra : Signature, Matching.Complete (SignatureExtension.query extra p) (TotalMatchWire.Bindable ids)
          (answers.map (SignatureExtension.liftSubst extra)))
    {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable} {answers : List Subst}
    (h : matchTerms T eqs bindable = .answer answers) :
    ∃ p σs, T.problem eqs = some p ∧ Aligned T.Denotes answers σs ∧
      Matching.Complete p (· ∈ bindable) σs := by
  obtain ⟨S, rules⟩ := T
  simp only [matchTerms] at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Option.isSome_iff_exists] at c1 c2
  obtain ⟨valid, P, hP⟩ := c1
  have hP' : Theory.problem ⟨S, []⟩ eqs = some P := hP
  split at h
  · cases h
  rename_i ids hids
  obtain ⟨p, hq, hpP⟩ := query_decode valid hP' c2
  rw [hq] at h
  simp only at h
  split at h
  · rename_i typed read
    cases h
    obtain ⟨raw, decodes, correct⟩ := ambient ids hq
    have ok := correct TableAmbient.atoms
    refine ⟨P, _, hP, readFamily_decodes valid decodes (fun σ hσ => ?_) read, ?_⟩
    · intro v hv
      have := (ok.sound _ (List.mem_map_of_mem hσ)).2 v (fun o => hv ?_)
      · exact embed_eq_var this
      · obtain ⟨e, he, occ⟩ := (query_observed _ p v).mp o.1
        exact ⟨e, he, .inl occ⟩
    · have moved := AtomMap.matching _ (fromApi _) (toApi_fromApi _)
        (fun e he => by
          obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
          exact ⟨fromApi_lift _ e₀.lhs, fromApi_lift _ e₀.rhs⟩) ok
      rw [hpP] at moved
      simp only [encodable, Bool.and_eq_true] at c2
      refine complete_congr (fun v hv => ?_) moved
      have hv' := (observed_iff hP' v).mp hv
      exact bindableIds_spec hids (pattern_fits c2.1) v hv'
  · cases h

end TamarinAlgebra.Api
