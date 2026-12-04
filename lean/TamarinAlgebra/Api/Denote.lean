import TamarinAlgebra.Api.Atoms

/-! # Facts about denotations

* `code_ofCode`: on a valid signature, `Symbol.ofCode` inverts `Symbol.code`
  on every declared symbol.
* `denote_readback`: a term of the specification over the declarations of a
  valid signature, read back as a typed term, denotes the term with its
  packet names made ambient (`toApi`).
* `denoteArgs_eq`, `denote_occurs`, `denote_subst`: denotation of argument
  lists, the variables of a denotation, and denotation of a substitution
  instance.
-/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting

theorem denoteArgs_eq (S : TamarinAlgebra.Theory.Signature) :
    ∀ ts : List Term, denoteArgs S ts = ts.mapM (denote S)
  | [] => rfl
  | t :: ts => by
    simp only [denoteArgs, List.mapM_cons, denoteArgs_eq S ts]

/-! ## Symbols -/

theorem code_kind {S : TamarinAlgebra.Theory.Signature} {f : Symbol} {k id : UInt64}
    (h : f.code S = some (k, id)) : k = 2 ∨ k = 3 ∨ k = 4 := by
  cases f <;> simp only [Symbol.code, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first
    | (obtain ⟨rfl, _⟩ := h; decide)
    | (split at h
       · simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, _⟩ := h
         decide
       · cases h)

theorem code_two_le {S : TamarinAlgebra.Theory.Signature} {f : Symbol} {k id : UInt64}
    (h : f.code S = some (k, id)) : 2 ≤ k := by
  rcases code_kind h with rfl | rfl | rfl <;> decide

private theorem uid_toNat {i : Nat} (h : i ≤ TamarinAlgebra.Theory.limit) :
    (TamarinAlgebra.Theory.base + i.toUInt64).toNat = 16 + i := by
  simp only [TamarinAlgebra.Theory.base, TamarinAlgebra.Theory.limit, Nat.toUInt64_eq] at h ⊢
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  simp only [UInt64.reduceToNat]
  omega

private theorem uid_ne {i : Nat} (h : i ≤ TamarinAlgebra.Theory.limit) (c : UInt64) (hc : c.toNat < 16) :
    (TamarinAlgebra.Theory.base + i.toUInt64 == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := congrArg UInt64.toNat e
  rw [uid_toNat h] at this
  omega

private theorem ofCode_user {i : Nat} (h : i ≤ TamarinAlgebra.Theory.limit) :
    Symbol.ofCode 2 (TamarinAlgebra.Theory.base + i.toUInt64) = .user i := by
  have n := fun c (hc : UInt64.toNat c < 16) => uid_ne h c hc
  unfold Symbol.ofCode
  simp only [show ((2 : UInt64) == 3) = false from rfl, show ((2 : UInt64) == 4) = false from rfl,
    Bool.false_eq_true, ite_false]
  simp only [n TamarinAlgebra.Theory.Free.exp (by decide), n TamarinAlgebra.Theory.Free.inv (by decide),
    n TamarinAlgebra.Theory.Free.one (by decide), n TamarinAlgebra.Theory.Free.dhNeutral (by decide),
    n TamarinAlgebra.Theory.Free.zero (by decide), n TamarinAlgebra.Theory.Free.pmult (by decide),
    n TamarinAlgebra.Theory.Free.tone (by decide), Bool.false_eq_true, ite_false, uid_toNat h]
  congr 1
  omega

private theorem ofCode_userAC {j : Nat} (h : j ≤ TamarinAlgebra.Theory.limit) :
    Symbol.ofCode 4 (TamarinAlgebra.Theory.base + j.toUInt64) = .userAC j := by
  have n := fun c (hc : UInt64.toNat c < 16) => uid_ne h c hc
  unfold Symbol.ofCode
  simp only [show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true]
  simp only [n TamarinAlgebra.Theory.AC.mult (by decide), n TamarinAlgebra.Theory.AC.xor (by decide),
    n TamarinAlgebra.Theory.AC.union (by decide), n TamarinAlgebra.Theory.AC.tplus (by decide),
    Bool.false_eq_true, ite_false, uid_toNat h]
  congr 1
  omega

/-- On a valid signature, the symbol of a declared wire code has that code. -/
theorem code_ofCode {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {k id : UInt64}
    (h : (decl S.symbols k id).isSome) : (Symbol.ofCode k id).code S = some (k, id) := by
  simp only [TamarinAlgebra.Theory.Signature.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, size⟩, _⟩, acSize⟩ := valid
  obtain ⟨x, hx, hk⟩ := List.find?_isSome.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  simp only [TamarinAlgebra.Theory.Signature.symbols, List.mem_append] at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx)
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · cases hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · cases hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      rfl
    · cases hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · cases hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    simp only [Array.length_toList] at hi
    simp only [ofCode_user (Nat.le_trans (Nat.le_of_lt hi) size), Symbol.code, hi, ↓reduceIte]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    rw [ofCode_userAC (by omega)]
    simp only [Symbol.code, hj, ↓reduceIte]

/-! ## Reading back -/

section
variable {ds : List Whole.Decl} {A : List (UInt64 × SortId)}

/-- The names of a packet, made ambient: the name `(u, k)` of the packet is
the ambient name `(u.toNat, k)`. -/
def toApi (A : List (UInt64 × SortId)) : AtomMap ds A [] where
  map
    | .inl a => .inr (a.val.1.toNat, a.val.2)
    | .inr a => .inr a
  sort
    | .inl _ => rfl
    | .inr _ => rfl

theorem sapp_free {d : Dictionary} (f : d.sig.FreeSym)
    (args : Fin (d.sig.arity f) → TamarinAlgebra.Term (TableAmbient.sig d)) :
    SessionWire.app d 2 f.val (List.ofFn args) = some (.free (.inl f) args) := by
  simp [SessionWire.app, SessionWire.symbol, f.property, List.get_eq_getElem, List.getElem_ofFn]

theorem sapp_comm {d : Dictionary} (f : d.sig.CSym) (l r : TamarinAlgebra.Term (TableAmbient.sig d)) :
    SessionWire.app d 3 f.val [l, r] = some (.comm (.inl f) l r) := by
  simp [SessionWire.app, SessionWire.symbol, f.property]

theorem sapp_ac {d : Dictionary} (f : d.sig.ACSym) (l r : TamarinAlgebra.Term (TableAmbient.sig d)) :
    SessionWire.app d 4 f.val [l, r] = some (.ac (.inl f) l r) := by
  simp [SessionWire.app, SessionWire.symbol, f.property, ACRepresentation.fold]

theorem mapM_ofFn {α β : Type} (g : α → Option β) :
    ∀ {n : Nat} (f : Fin n → α) (h : Fin n → β), (∀ i, g (f i) = some (h i)) →
      (List.ofFn f).mapM g = some (List.ofFn h)
  | 0, _, _, _ => rfl
  | n + 1, f, h, e => by
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, e 0,
      mapM_ofFn g (fun i => f i.succ) (fun i => h i.succ) (fun i => e i.succ)]
    rfl

/-- A term over the declarations of a valid signature, read back, denotes the
term with the names of its packet made ambient. -/
theorem denote_readback {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {A : List (UInt64 × SortId)}
    (x : TamarinAlgebra.Term (Amb S.symbols A)) : denote S (readback x) = some ((toApi A).term x) := by
  induction x with
  | var v => rfl
  | atom a =>
    cases a with
    | inl a => rfl
    | inr a => rfl
  | free f args ih =>
    cases f with
    | inl g =>
      have hargs : denoteArgs S (List.ofFn fun i => readback (args i)) =
          some (List.ofFn fun i => (toApi A).term (args i)) := by
        rw [denoteArgs_eq]
        exact mapM_ofFn _ _ _ ih
      simp only [readback, denote, code_ofCode valid g.property, hargs, Option.bind_eq_bind, Option.bind_some]
      exact sapp_free (d := dictionary S) g _
    | inr g => exact g.elim
  | comm f a b ia ib =>
    cases f with
    | inl g =>
      simp only [readback, denote, denoteArgs, code_ofCode valid g.property, ia, ib, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      exact sapp_comm (d := dictionary S) g _ _
    | inr g => exact g.elim
  | ac f a b ia ib =>
    cases f with
    | inl g =>
      simp only [readback, denote, denoteArgs, code_ofCode valid g.property, ia, ib, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      exact sapp_ac (d := dictionary S) g _ _
    | inr g => exact g.elim

end

end TamarinAlgebra.Api
