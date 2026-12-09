import TamarinAlgebra.Api.Denote
import TamarinAlgebra.Theory.TheoryFacts

/-! # The symbols and names of a theory

The lemmas behind the statements of `TamarinAlgebra/Contract.lean` about the
signature of a theory (`Api.sig_symbols`, `Api.sig_injective`,
`Api.sig_sorts`, `Api.sig_names`) and `Api.certify_valid`. The symbols of
`Theory.Sig T` are the declarations of `T.signature.symbols` (`Theory.Sig` is
`TableAmbient.sig` of `dictionary T.signature`), read by their wire codes;
`code_ofCode` says that `Symbol.ofCode` reads distinct declarations of a valid
signature as distinct symbols. -/

namespace TamarinAlgebra.Api
open TotalUnifyWire

private theorem info_mem {ds : List Whole.Decl} {k : UInt64} (f : TotalUnifyWire.Symbol ds k) :
    info f ∈ ds ∧ (info f).kind = k ∧ (info f).id = f.val := by
  have h : decl ds k f.val = some (info f) := by simp [info]
  unfold decl at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

private theorem decl_isSome {ds : List Whole.Decl} {d : Whole.Decl} (hd : d ∈ ds) :
    (decl ds d.kind d.id).isSome := by
  unfold decl
  exact List.find?_isSome.mpr ⟨d, hd, by simp⟩

private theorem mem_kind {ds : List Whole.Decl} {k : UInt64} {α : Type} {g : Whole.Decl → α} {x : α} :
    x ∈ ds.filterMap (fun d => if d.kind == k then some (g d) else none) ↔
      ∃ d ∈ ds, d.kind = k ∧ g d = x := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, e⟩
    by_cases hk : d.kind = k
    · simp only [hk, beq_self_eq_true, ite_true, Option.some.injEq] at e
      exact ⟨d, hd, hk, e⟩
    · simp [hk] at e
  · rintro ⟨d, hd, hk, rfl⟩
    exact ⟨d, hd, by simp [hk]⟩

/-- The symbol of a declaration of kind `k` of a signature is one of kind `k`
of `Theory.Sig`. -/
private theorem symbol_of_mem {ds : List Whole.Decl} {k : UInt64} {d : Whole.Decl} (hd : d ∈ ds)
    (hk : d.kind = k) : ∃ f : TotalUnifyWire.Symbol ds k, f.val = d.id :=
  ⟨⟨d.id, hk ▸ decl_isSome hd⟩, rfl⟩

theorem sig_symbols_of {T : Theory} (valid : T.signature.valid = true) :
    (∀ f, (T.freeSym f, T.Sig.arity f) ∈ T.freeSymbols) ∧
    (∀ f, T.cSym f ∈ T.cSymbols) ∧ (∀ f, T.acSym f ∈ T.acSymbols) ∧
    (∀ g n, (g, n) ∈ T.freeSymbols → ∃ f, T.freeSym f = g ∧ T.Sig.arity f = n) ∧
    (∀ g ∈ T.cSymbols, ∃ f, T.cSym f = g) ∧ (∀ g ∈ T.acSymbols, ∃ f, T.acSym f = g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (f | f)
    · obtain ⟨m, k, i⟩ := info_mem f
      exact mem_kind.2 ⟨info f, m, k, by rw [i]; rfl⟩
    · exact nomatch f
  · rintro (f | f)
    · obtain ⟨m, k, i⟩ := info_mem f
      exact mem_kind.2 ⟨info f, m, k, by rw [i]; rfl⟩
    · exact nomatch f
  · rintro (f | f)
    · obtain ⟨m, k, i⟩ := info_mem f
      exact mem_kind.2 ⟨info f, m, k, by rw [i]; rfl⟩
    · exact nomatch f
  · intro g n h
    obtain ⟨d, hd, k, e⟩ := mem_kind.1 h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨f, hf⟩ := symbol_of_mem hd k
    refine ⟨.inl f, by simp only [Theory.freeSym, hf], ?_⟩
    show (info f).inputs.length = d.inputs.length
    obtain ⟨m, k', i'⟩ := info_mem f
    rw [Theory.symbols_unique valid m hd (k'.trans k.symm) (i'.trans hf)]
  · intro g h
    obtain ⟨d, hd, k, rfl⟩ := mem_kind.1 h
    obtain ⟨f, hf⟩ := symbol_of_mem hd k
    exact ⟨.inl f, by simp only [Theory.cSym, hf]⟩
  · intro g h
    obtain ⟨d, hd, k, rfl⟩ := mem_kind.1 h
    obtain ⟨f, hf⟩ := symbol_of_mem hd k
    exact ⟨.inl f, by simp only [Theory.acSym, hf]⟩

theorem sig_injective_of {T : Theory} (valid : T.signature.valid = true) :
    (∀ f f', T.freeSym f = T.freeSym f' → f = f') ∧ (∀ f f', T.cSym f = T.cSym f' → f = f') ∧
    (∀ f f', T.acSym f = T.acSym f' → f = f') ∧ (∀ f f', T.freeSym f ≠ T.cSym f') ∧
    (∀ f f', T.freeSym f ≠ T.acSym f') ∧ (∀ f f', T.cSym f ≠ T.acSym f') := by
  have code : ∀ {k : UInt64} (f : TotalUnifyWire.Symbol T.signature.symbols k),
      (Symbol.ofCode k f.val).code T.signature = some (k, f.val) :=
    fun f => code_ofCode valid f.property
  have same : ∀ {k k' : UInt64} (f : TotalUnifyWire.Symbol T.signature.symbols k)
      (f' : TotalUnifyWire.Symbol T.signature.symbols k'),
      Symbol.ofCode k f.val = Symbol.ofCode k' f'.val → k = k' ∧ f.val = f'.val := by
    intro k k' f f' e
    have := (code f).symm.trans (e ▸ code f')
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro f f'
    rcases f with f | f
    · rcases f' with f' | f'
      · intro e
        first
          | exact congrArg Sum.inl (Subtype.ext (same f f' e).2)
          | exact absurd (same f f' e).1 (by decide)
      · exact f'.elim
    · exact f.elim

theorem sig_sorts_of {T : Theory} (nat : T.signature.nat = false) :
    (∀ f, T.Sig.outputSort f = .msg ∧ ∀ i, T.Sig.inputSort f i = .msg) ∧
    (∀ f, T.Sig.cSort f = .msg) ∧ (∀ f, T.Sig.acSort f = .msg) := by
  have out : ∀ {k : UInt64} (f : TotalUnifyWire.Symbol T.signature.symbols k), sortOf (info f).output = .msg :=
    fun f => by rw [(Theory.symbols_msg nat (info_mem f).1).1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro (f | f)
    · refine ⟨out f, fun i => ?_⟩
      have hx : (info f).inputs.get i = TamarinAlgebra.Theory.msgSort :=
        (Theory.symbols_msg nat (info_mem f).1).2 _ (List.get_mem _ _)
      exact (congrArg sortOf hx).trans rfl
    · exact nomatch f
  · rintro (f | f)
    · exact out f
    · exact nomatch f
  · rintro (f | f)
    · exact out f
    · exact nomatch f

theorem sig_names_of (T : Theory) :
    (∀ a : T.Sig.Atom, T.name (T.nameOf a).1 (T.nameOf a).2 = a) ∧
    (∀ i s, T.nameOf (T.name i s) = (i, s)) ∧
    (∀ i s, T.Sig.atomSort (T.name i s) = s) ∧
    (∀ i s, T.denote (.name i s) = some (.atom (T.name i s))) := by
  refine ⟨fun a => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rcases a with a | ⟨i, s⟩
  · exact (List.not_mem_nil a.property).elim
  · rfl

theorem certify_valid_of {T : Theory} {budget : Nat} (h : certify T budget = .accepted) :
    T.signature.valid = true := by
  unfold certify at h
  split at h
  · rename_i c
    simp only [Theory.wellFormed, Bool.and_eq_true] at c
    exact c.1.1
  · cases h

/-- `matchTerms` answers only on rows that fit in words. -/
theorem matchTerms_encodable {T : Theory} {eqs : List (Term × Term)} {bindable : List Variable}
    {answers : List Subst} (h : matchTerms T eqs bindable = .answer answers) :
    encodable T.signature (sides eqs) = true := by
  unfold matchTerms at h
  by_cases e : encodable T.signature (sides eqs) = true
  · exact e
  · have e' : encodable T.signature (sides eqs) = false := by simpa using e
    simp only [e'] at h
    split at h <;> simp at h

/-- No variable is bindable: the identifiers of the bindable variables exist. -/
theorem bindableIds_nil (eqs : List (Term × Term)) : ∃ ids, bindableIds eqs [] = some ids := by
  simp [bindableIds]

end TamarinAlgebra.Api
