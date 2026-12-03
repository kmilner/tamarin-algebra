import TamarinAlgebra.Api.Denote
import TamarinAlgebra.Theory.TheoryRules

/-! # Encoded terms decode to their denotations

`Term.argRows` writes a list of terms as node rows. This file proves that the
decoders of `Spec/Wire/` read those rows back as the denotations of the terms:

* `rows_decode`, `argRows_decode`: for any row reader that reads a variable
  row, a name row and an application row as the specification does
  (`Decoder`), the rows of a denoting term decode, and the row of its root holds
  a term related to its denotation.
* `graph_decode`: the reader of a unification or matching query and of a
  table (`TotalUnifyWire.graph`); its terms, with their names made ambient,
  are the denotations.
* `extend_decode`: the reader of the further rows of a call on a table
  (`SessionWire.extend`); on a table without names its terms are the
  denotations.
-/

namespace TamarinAlgebra.Api
open TotalUnifyWire Rewriting

/-! ## Arrays -/

private theorem append_cancel {α} {R S S' : Array α} (h : R ++ S = R ++ S') : S = S' := by
  apply Array.toList_inj.mp
  have := congrArg Array.toList h
  simp only [Array.toList_append] at this
  exact List.append_cancel_left this

private theorem index_lt {α} {xs : Array α} {i : Nat} {u : α} (h : xs[i]? = some u) : i < xs.size := by
  apply Classical.byContradiction
  intro no
  rw [Array.getElem?_eq_none (by omega)] at h
  cases h

theorem toNat_small {n : Nat} (h : n < UInt64.size) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-! ## The shape of the rows -/

theorem sortWord_eq (s : SortId) : sortWord s = sortCode s := by cases s <;> rfl

mutual
theorem rows_prefix (S : TamarinAlgebra.Theory.Signature) :
    ∀ (t : Term) (R : Array (Array UInt64)), ∃ S', t.rows S R = R ++ S'
  | .var id s, R => ⟨#[#[0, id.toUInt64, sortCode s]], by simp [Term.rows, sortWord_eq]⟩
  | .name id s, R => ⟨#[#[1, id.toUInt64, sortCode s]], by simp [Term.rows, sortWord_eq]⟩
  | .app f args, R => by
    obtain ⟨S', cs, h⟩ := argRows_prefix S args R #[]
    refine ⟨S'.push (#[((f.code S).getD (0, 0)).1, ((f.code S).getD (0, 0)).2] ++ (#[] ++ cs)), ?_⟩
    simp only [Term.rows, h, Array.append_push]

theorem argRows_prefix (S : TamarinAlgebra.Theory.Signature) :
    ∀ (ts : List Term) (R : Array (Array UInt64)) (roots : Array UInt64),
      ∃ S' cs, Term.argRows S ts R roots = (R ++ S', roots ++ cs)
  | [], R, roots => ⟨#[], #[], by simp [Term.argRows]⟩
  | t :: ts, R, roots => by
    obtain ⟨S₁, h₁⟩ := rows_prefix S t R
    obtain ⟨S₂, cs, h₂⟩ := argRows_prefix S ts (t.rows S R) (roots.push ((t.rows S R).size - 1).toUInt64)
    refine ⟨S₁ ++ S₂, #[((t.rows S R).size - 1).toUInt64] ++ cs, ?_⟩
    simp only [Term.argRows]
    rw [h₂, h₁]
    simp [Array.append_assoc]
end

/-! ## Readers of rows -/

section Generic
variable {α : Type}

/-- One step of a reader of rows: read the row against the rows read so far. -/
def stepWith (N : Array α → Array UInt64 → Option α) (acc : Array α) (r : Array UInt64) :
    Option (Array α) := do return acc.push (← N acc r)

theorem fold_extends (N : Array α → Array UInt64 → Option α) :
    ∀ (xs : List (Array UInt64)) (acc b : Array α),
      xs.foldlM (stepWith N) acc = some b →
      b.size = acc.size + xs.length ∧ ∀ i, i < acc.size → b[i]? = acc[i]?
  | [], acc, b, h => by
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | x :: xs, acc, b, h => by
    simp only [List.foldlM_cons] at h
    cases hn : N acc x with
    | none => simp [stepWith, hn] at h
    | some v =>
      simp only [stepWith, hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      obtain ⟨sz, pre⟩ := fold_extends N xs _ _ h
      refine ⟨by simp only [sz, Array.size_push, List.length_cons]; omega, fun i hi => ?_⟩
      rw [pre i (by simp only [Array.size_push]; omega), Array.getElem?_push]
      simp only [show i ≠ acc.size by omega, ite_false]

variable (S : TamarinAlgebra.Theory.Signature) (N : Array α → Array UInt64 → Option α)
  (Rel : α → TamarinAlgebra.Term (Sig S) → Prop) (L : List (Array UInt64)) (bound : Nat)

/-- A reader of rows that reads a variable row, a name row of `L` and an
application row as `denote` does, up to `Rel`, while fewer than `bound` rows
have been read. -/
structure Decoder : Prop where
  var : ∀ (acc : Array α) (id : Nat) (s : SortId), acc.size < bound → id < UInt64.size →
    ∃ x, N acc #[0, id.toUInt64, sortCode s] = some x ∧ Rel x (.var ⟨id, s⟩)
  name : ∀ (acc : Array α) (id : Nat) (s : SortId), acc.size < bound → id < UInt64.size →
    #[1, id.toUInt64, sortCode s] ∈ L →
    ∃ x, N acc #[1, id.toUInt64, sortCode s] = some x ∧ Rel x (.atom (.inr (id, s)))
  app : ∀ (acc : Array α) (k wid : UInt64) (cs : Array UInt64) xs ys y, acc.size < bound → 2 ≤ k →
    cs.toList.mapM (fun i => acc[i.toNat]?) = some xs → Aligned Rel xs ys →
    SessionWire.app (dictionary S) k wid ys = some y →
    ∃ x, N acc (#[k, wid] ++ cs) = some x ∧ Rel x y

theorem denote_app {S : TamarinAlgebra.Theory.Signature} {f : Symbol} {args : List Term}
    {y : TamarinAlgebra.Term (Sig S)} (h : denote S (.app f args) = some y) :
    ∃ k wid ys, f.code S = some (k, wid) ∧ denoteArgs S args = some ys ∧
      SessionWire.app (dictionary S) k wid ys = some y := by
  simp only [denote, Option.bind_eq_bind] at h
  cases hc : f.code S with
  | none => simp [hc] at h
  | some c =>
    obtain ⟨k, wid⟩ := c
    cases ha : denoteArgs S args with
    | none => simp [hc, ha] at h
    | some ys =>
      simp only [hc, ha, Option.bind_some] at h
      exact ⟨k, wid, ys, rfl, rfl, h⟩

theorem denoteArgs_cons {S : TamarinAlgebra.Theory.Signature} {t : Term} {ts : List Term}
    {ys : List (TamarinAlgebra.Term (Sig S))} (h : denoteArgs S (t :: ts) = some ys) :
    ∃ y ys', ys = y :: ys' ∧ denote S t = some y ∧ denoteArgs S ts = some ys' := by
  simp only [denoteArgs, Option.bind_eq_bind] at h
  cases h₁ : denote S t with
  | none => simp [h₁] at h
  | some y =>
    cases h₂ : denoteArgs S ts with
    | none => simp [h₁, h₂] at h
    | some ys' =>
      simp only [h₁, h₂, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      exact ⟨y, ys', h.symm, rfl, rfl⟩

variable {S N Rel L bound}

mutual
theorem rows_decode (D : Decoder S N Rel L bound) (hb : bound ≤ UInt64.size) :
    ∀ (t : Term) (y : TamarinAlgebra.Term (Sig S)), denote S t = some y → t.fits = true →
      ∀ (R S' : Array (Array UInt64)) (acc : Array α), t.rows S R = R ++ S' → acc.size = R.size →
        (R ++ S').size ≤ bound → (∀ r ∈ S'.toList, r ∈ L) →
        ∃ b, S'.toList.foldlM (stepWith N) acc = some b ∧
          ∃ x, b[(R ++ S').size - 1]? = some x ∧ Rel x y
  | .var id s, y, hy, hf, R, S', acc, hr, hs, hsz, hL => by
    simp only [denote, Option.some.injEq] at hy
    subst hy
    simp only [Term.fits, decide_eq_true_eq] at hf
    have hS : S' = #[#[0, id.toUInt64, sortCode s]] :=
      append_cancel (hr.symm.trans (by simp [Term.rows, sortWord_eq]))
    subst hS
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hsz
    obtain ⟨x, hx, rx⟩ := D.var acc id s (by omega) hf
    refine ⟨acc.push x, by simp [stepWith, hx], x, ?_, rx⟩
    rw [show (R ++ #[#[0, id.toUInt64, sortCode s]]).size - 1 = acc.size by simp [hs]]
    simp
  | .name id s, y, hy, hf, R, S', acc, hr, hs, hsz, hL => by
    simp only [denote, Option.some.injEq] at hy
    subst hy
    simp only [Term.fits, decide_eq_true_eq] at hf
    have hS : S' = #[#[1, id.toUInt64, sortCode s]] :=
      append_cancel (hr.symm.trans (by simp [Term.rows, sortWord_eq]))
    subst hS
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hsz
    obtain ⟨x, hx, rx⟩ := D.name acc id s (by omega) hf (hL _ (by simp))
    refine ⟨acc.push x, by simp [stepWith, hx], x, ?_, rx⟩
    rw [show (R ++ #[#[1, id.toUInt64, sortCode s]]).size - 1 = acc.size by simp [hs]]
    simp
  | .app f args, y, hy, hf, R, S', acc, hr, hs, hsz, hL => by
    obtain ⟨k, wid, ys, hc, hys, happ⟩ := denote_app hy
    simp only [Term.fits] at hf
    obtain ⟨S₁, cs, ha⟩ := argRows_prefix S args R #[]
    have hS : S' = S₁.push (#[k, wid] ++ cs) :=
      append_cancel (hr.symm.trans (by simp only [Term.rows, ha, hc, Option.getD_some, Array.append_push,
        Array.empty_append]))
    subst hS
    simp only [Array.size_append, Array.size_push] at hsz
    obtain ⟨a, ha1, xs, hxs, rxs⟩ := argRows_decode D hb args ys hys hf R #[] S₁ cs acc ha hs
      (by simp only [Array.size_append]; omega)
      (fun r hr => hL r (by simp [hr]))
    have aSize := (fold_extends N _ _ _ ha1).1
    obtain ⟨x, hx, rx⟩ := D.app a k wid cs xs ys y (by simp only [aSize, hs, Array.length_toList]; omega)
      (code_two_le hc) hxs rxs happ
    refine ⟨a.push x, ?_, x, ?_, rx⟩
    · rw [Array.toList_push, List.foldlM_append, ha1]
      simp [stepWith, hx]
    · have : (R ++ S₁.push (#[k, wid] ++ cs)).size - 1 = a.size := by
        simp only [Array.size_append, Array.size_push, aSize, hs, Array.length_toList]
        omega
      rw [this]
      simp

theorem argRows_decode (D : Decoder S N Rel L bound) (hb : bound ≤ UInt64.size) :
    ∀ (ts : List Term) (ys : List (TamarinAlgebra.Term (Sig S))), denoteArgs S ts = some ys →
      Term.fitsArgs ts = true →
      ∀ (R : Array (Array UInt64)) (roots : Array UInt64) (S' : Array (Array UInt64)) (cs : Array UInt64)
        (acc : Array α), Term.argRows S ts R roots = (R ++ S', roots ++ cs) → acc.size = R.size →
        (R ++ S').size ≤ bound → (∀ r ∈ S'.toList, r ∈ L) →
        ∃ b, S'.toList.foldlM (stepWith N) acc = some b ∧
          ∃ xs, cs.toList.mapM (fun i => b[i.toNat]?) = some xs ∧ Aligned Rel xs ys
  | [], ys, hys, _, R, roots, S', cs, acc, h, _, _, _ => by
    simp only [denoteArgs, Option.some.injEq] at hys
    subst hys
    simp only [Term.argRows, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : S' = #[] := append_cancel (h1.symm.trans Array.append_empty.symm)
    have e2 : cs = #[] := append_cancel (h2.symm.trans Array.append_empty.symm)
    subst e1 e2
    exact ⟨acc, rfl, [], rfl, trivial⟩
  | t :: ts, ys, hys, hf, R, roots, S', cs, acc, h, hs, hsz, hL => by
    obtain ⟨y, ys', rfl, hy, hys'⟩ := denoteArgs_cons hys
    simp only [Term.fitsArgs, Bool.and_eq_true] at hf
    obtain ⟨S₁, h₁⟩ := rows_prefix S t R
    obtain ⟨S₂, cs₂, h₂⟩ := argRows_prefix S ts (t.rows S R) (roots.push ((t.rows S R).size - 1).toUInt64)
    have hall : Term.argRows S (t :: ts) R roots =
        (R ++ (S₁ ++ S₂), roots ++ (#[((t.rows S R).size - 1).toUInt64] ++ cs₂)) := by
      simp only [Term.argRows]
      rw [h₂, h₁]
      simp [Array.append_assoc]
    rw [hall] at h
    simp only [Prod.mk.injEq] at h
    have hS := append_cancel h.1
    have hcs := append_cancel h.2
    subst hS hcs
    simp only [Array.size_append] at hsz
    obtain ⟨a, ha, x, hax, rx⟩ := rows_decode D hb t y hy hf.1 R S₁ acc h₁ hs
      (by simp only [Array.size_append]; omega) (fun r hr => hL r (by simp [hr]))
    have aSize := (fold_extends N _ _ _ ha).1
    obtain ⟨b, hb', xs, hxs, rxs⟩ := argRows_decode D hb ts ys' hys' hf.2 (R ++ S₁) _ S₂ cs₂ a
      (by rw [← h₁]; exact h₂) (by simp [aSize, hs]) (by simp only [Array.append_assoc, Array.size_append]; omega)
      (fun r hr => hL r (by simp [hr]))
    have bExt := (fold_extends N _ _ _ hb').2
    refine ⟨b, ?_, x :: xs, ?_, rx, rxs⟩
    · rw [Array.toList_append, List.foldlM_append, ha]
      exact hb'
    · have rnat : ((t.rows S R).size - 1).toUInt64.toNat = (R ++ S₁).size - 1 := by
        rw [h₁]
        have : UInt64.size = 18446744073709551616 := rfl
        exact toNat_small (by simp only [Array.size_append]; omega)
      have hbx : b[((t.rows S R).size - 1).toUInt64.toNat]? = some x := by
        rw [rnat, bExt _ (index_lt hax), hax]
      rw [show (#[((t.rows S R).size - 1).toUInt64] ++ cs₂).toList =
          ((t.rows S R).size - 1).toUInt64 :: cs₂.toList by simp, List.mapM_cons, hbx, hxs]
      rfl
end

end Generic

/-! ## Unification and matching queries, and tables: `graph` -/

/-- The name a row declares, as `graph` collects them. -/
def atomOf (row : Array UInt64) : Option (UInt64 × SortId) :=
  match row.toList with
  | [1, id, s] => some (id, sortOf s)
  | _ => none

/-- The names of the rows of a packet. -/
def atomsOf (ns : Array (Array UInt64)) : List (UInt64 × SortId) := (ns.toList.filterMap atomOf).eraseDups

theorem graph_eq (ds : Array UInt64) (ns : Array (Array UInt64)) :
    graph ds ns = (Whole.declarations ds.toList).bind fun dl =>
      (ns.toList.foldlM (stepWith (node ⟨dl, atomsOf ns⟩)) #[]).bind
        fun ts => some ⟨⟨dl, atomsOf ns⟩, ts⟩ := by
  unfold graph
  simp only [Array.foldlM_toList]
  rfl

theorem graph_some {decls : Array UInt64} {ns : Array (Array UInt64)} {d : Dictionary} {ts : Array (TamarinAlgebra.Term d.sig)}
    (h : graph decls ns = some ⟨d, ts⟩) :
    Whole.declarations decls.toList = some d.decls ∧ d.atoms = atomsOf ns ∧
      ns.toList.foldlM (stepWith (node d)) #[] = some ts := by
  rw [graph_eq] at h
  cases hdl : Whole.declarations decls.toList with
  | none => simp [hdl] at h
  | some dl =>
    rw [hdl, Option.bind_some] at h
    cases hf : ns.toList.foldlM (stepWith (node ⟨dl, atomsOf ns⟩)) #[] with
    | none => rw [hf] at h; cases h
    | some ts' =>
      rw [hf, Option.bind_some, Option.some.injEq] at h
      cases h
      exact ⟨rfl, rfl, hf⟩

/-- A term of a query or a table with its names made ambient. -/
abbrev api {ds : List Whole.Decl} {A : List (UInt64 × SortId)} (x : TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig) :
    TamarinAlgebra.Term (Amb ds []) :=
  (toApi A).term (TableAmbient.liftTerm x)

theorem api_fold {ds : List Whole.Decl} {A : List (UInt64 × SortId)} (f : (⟨ds, A⟩ : Dictionary).sig.ACSym)
    (a : TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig) (as : List (TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig)) :
    api (ACRepresentation.fold f a as) = ACRepresentation.fold (sig := Amb ds []) (.inl f) (api a) (as.map api) := by
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    show TamarinAlgebra.Term.ac (sig := Amb ds []) (.inl f) (api a) (api (ACRepresentation.fold f b bs)) = _
    rw [ih]
    rfl

theorem aligned_eq_map {α β : Type} {F : α → β} :
    ∀ {xs : List α} {ys : List β}, Aligned (fun x y => F x = y) xs ys → ys = xs.map F
  | [], [], _ => rfl
  | x :: xs, y :: ys, ⟨h, t⟩ => by rw [aligned_eq_map t, ← h]; rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem aligned_eq {α : Type} : ∀ {xs ys : List α}, Aligned (fun x y => x = y) xs ys → ys = xs
  | xs, ys, h => by simpa using aligned_eq_map (F := id) h

/-- An application of a query or a table, with its names made ambient, is the
application `denote` builds. -/
theorem app_api {ds : List Whole.Decl} {A : List (UInt64 × SortId)} {k wid : UInt64}
    {xs : List (TamarinAlgebra.Term (⟨ds, A⟩ : Dictionary).sig)} {y : TamarinAlgebra.Term (Amb ds [])}
    (h : SessionWire.app ⟨ds, []⟩ k wid (xs.map api) = some y) :
    ∃ x, TotalUnifyWire.app ⟨ds, A⟩ k wid xs = some x ∧ api x = y := by
  unfold SessionWire.app at h
  by_cases k2 : (k == 2) = true
  · simp only [k2, ite_true] at h
    by_cases hs : (decl ds 2 wid).isSome
    · simp only [SessionWire.symbol, hs, dite_true, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hl
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        rw [List.length_map] at hl
        refine ⟨.free ⟨wid, hs⟩ fun i => xs.get ⟨i.val, hl.symm ▸ i.isLt⟩, ?_, ?_⟩
        · unfold TotalUnifyWire.app
          simp only [k2, ite_true, Option.bind_eq_bind]
          rw [resolve_some hs]
          simp only [Option.bind_some, hl, dite_true, Option.pure_def]
        · show TamarinAlgebra.Term.free (sig := Amb ds []) (.inl ⟨wid, hs⟩) (fun i => api (xs.get _)) = _
          congr 1
          funext i
          simp
      · cases h
    · simp [SessionWire.symbol, hs] at h
  · by_cases k3 : (k == 3) = true
    · simp only [k2, k3, Bool.false_eq_true, ite_false, ite_true] at h
      by_cases hs : (decl ds 3 wid).isSome
      · simp only [SessionWire.symbol, hs, dite_true, Option.bind_eq_bind, Option.bind_some] at h
        match xs, h with
        | [l, r], h =>
          simp only [List.map_cons, List.map_nil, Option.pure_def, Option.some.injEq] at h
          subst h
          refine ⟨.comm ⟨wid, hs⟩ l r, ?_, rfl⟩
          unfold TotalUnifyWire.app
          simp only [k2, k3, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind]
          rw [resolve_some hs]
          rfl
      · simp [SessionWire.symbol, hs] at h
    · by_cases k4 : (k == 4) = true
      · simp only [k2, k3, k4, Bool.false_eq_true, ite_false, ite_true] at h
        by_cases hs : (decl ds 4 wid).isSome
        · simp only [SessionWire.symbol, hs, dite_true, Option.bind_eq_bind, Option.bind_some] at h
          match xs, h with
          | l :: r :: rs, h =>
            simp only [List.map_cons, Option.pure_def, Option.some.injEq] at h
            subst h
            refine ⟨.ac ⟨wid, hs⟩ l (ACRepresentation.fold ⟨wid, hs⟩ r rs), ?_, ?_⟩
            · unfold TotalUnifyWire.app
              simp only [k2, k3, k4, Bool.false_eq_true, ite_false, ite_true, Option.bind_eq_bind]
              rw [resolve_some hs]
              rfl
            · show TamarinAlgebra.Term.ac (sig := Amb ds []) (.inl ⟨wid, hs⟩) (api l)
                (api (ACRepresentation.fold ⟨wid, hs⟩ r rs)) = _
              rw [api_fold]
        · simp [SessionWire.symbol, hs] at h
      · simp [k2, k3, k4] at h

private theorem sortCode_le (s : SortId) : sortCode s ≤ 4 := by cases s <;> decide

theorem node_leaf {d : Dictionary} (acc : Array (TamarinAlgebra.Term d.sig)) (k id : UInt64) (s : SortId)
    (hk : k ≤ 1) : node d acc #[k, id, sortCode s] = leaf d k id (sortCode s) := by
  simp [node, hk]

theorem node_app {d : Dictionary} (acc : Array (TamarinAlgebra.Term d.sig)) (k id : UInt64) (cs : Array UInt64)
    (hk : 2 ≤ k) : node d acc (#[k, id] ++ cs) =
      (cs.toList.mapM fun i => acc[i.toNat]?).bind (TotalUnifyWire.app d k id) := by
  have big : ¬ k ≤ 1 := by
    intro le
    have := UInt64.le_iff_toNat_le.mp le
    have := UInt64.le_iff_toNat_le.mp hk
    simp only [UInt64.reduceToNat] at *
    omega
  simp [node, big]

/-- `graph` reads query and table rows as `denote` does, names made ambient. -/
theorem graphDecoder {S : TamarinAlgebra.Theory.Signature} {A : List (UInt64 × SortId)} (L : List (Array UInt64))
    (hA : ∀ (id : UInt64) (s : SortId), #[1, id, sortCode s] ∈ L → (id, s) ∈ A) :
    Decoder S (node ⟨S.symbols, A⟩) (fun x y => api x = y) L UInt64.size where
  var acc id s _ fits := by
    refine ⟨_, by rw [node_leaf _ _ _ _ (by decide), leaf_var], ?_⟩
    rw [toNat_small fits]
    rfl
  name acc id s _ fits mem := by
    refine ⟨.atom ⟨(id.toUInt64, s), hA _ _ mem⟩, by
      rw [node_leaf _ _ _ _ (by decide)]
      exact leaf_atom (d := ⟨S.symbols, A⟩) ⟨(id.toUInt64, s), hA _ _ mem⟩, ?_⟩
    show TamarinAlgebra.Term.atom (sig := Amb S.symbols []) (.inr (id.toUInt64.toNat, s)) = _
    rw [toNat_small fits]
  app acc k wid cs xs ys y _ hk hxs rxs happ := by
    rw [aligned_eq_map rxs] at happ
    obtain ⟨x, hx, rx⟩ := app_api happ
    exact ⟨x, by rw [node_app _ _ _ _ hk, hxs, Option.bind_some, hx], rx⟩

theorem mem_atomsOf {ns : Array (Array UInt64)} {id : UInt64} {s : SortId} (h : #[1, id, sortCode s] ∈ ns.toList) :
    (id, s) ∈ atomsOf ns := by
  unfold atomsOf
  rw [List.mem_eraseDups, List.mem_filterMap]
  refine ⟨_, h, ?_⟩
  cases s <;> rfl

/-- The rows of denoting terms, read by `graph`: their roots hold the
denotations, names made ambient. -/
theorem graph_decode {S : TamarinAlgebra.Theory.Signature} (valid : S.valid) {ts : List Term}
    {ys : List (TamarinAlgebra.Term (Sig S))} (hys : denoteArgs S ts = some ys) (enc : encodable S ts = true) :
    ∃ bs xs, graph S.declarations (encode S ts).1 = some ⟨⟨S.symbols, atomsOf (encode S ts).1⟩, bs⟩ ∧
      (encode S ts).2.toList.mapM (fun i => bs[i.toNat]?) = some xs ∧ Aligned (fun x y => api x = y) xs ys := by
  simp only [encodable, Bool.and_eq_true, decide_eq_true_eq] at enc
  have shape : Term.argRows S ts #[] #[] = (#[] ++ (encode S ts).1, #[] ++ (encode S ts).2) := by
    simp [encode]
  obtain ⟨b, hb, xs, hxs, rxs⟩ := argRows_decode (graphDecoder (A := atomsOf (encode S ts).1)
    (encode S ts).1.toList (fun _ _ m => mem_atomsOf m)) (Nat.le_refl _) ts ys hys enc.1 #[] #[] _ _ #[]
    shape rfl (by simp only [Array.empty_append]; exact Nat.le_of_lt enc.2) (fun _ h => h)
  refine ⟨b, xs, ?_, hxs, rxs⟩
  rw [graph_eq, TamarinAlgebra.Theory.declarations_decode valid]
  simp only [Option.bind_some, hb]

/-! ## Calls on a table: `SessionWire.extend` -/

/-- A row of a call on a table, moved after the `off` rows of the table
(`TamarinAlgebra.Theory.moveRows`). -/
def moveRow (off k : Nat) (row : Array UInt64) : Array UInt64 :=
  match row.toList with
  | kind :: id :: children =>
    if kind ≤ 1 then row else (kind :: id :: children.map (TamarinAlgebra.Theory.place off k)).toArray
  | _ => row

theorem moveRows_toList (off : Nat) (rows : Array (Array UInt64)) :
    (TamarinAlgebra.Theory.moveRows off rows).toList = rows.toList.mapIdx (moveRow off) := by
  simp only [TamarinAlgebra.Theory.moveRows, Array.toList_mapIdx]
  rfl

theorem fetch_place {d : Dictionary} {off k : Nat} {base : Array (TamarinAlgebra.Term d.sig)}
    {more : Array (TamarinAlgebra.Term (TableAmbient.sig d))} (hb : base.size = off) (hm : more.size = k)
    (small : off + k < UInt64.size) (i : UInt64) :
    SessionWire.fetch base more (TamarinAlgebra.Theory.place off k i).toNat = more[i.toNat]? := by
  unfold TamarinAlgebra.Theory.place SessionWire.fetch
  rw [toNat_small (by have := Nat.min_le_right i.toNat k; omega)]
  split
  · omega
  rw [show off + min i.toNat k - base.size = min i.toNat k by omega]
  by_cases lt : i.toNat < k
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega), Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The reader of the further rows of a call, moved after the rows of the
table, as a reader of the rows themselves. -/
def sessionNode {d : Dictionary} (base : Array (TamarinAlgebra.Term d.sig))
    (acc : Array (TamarinAlgebra.Term (TableAmbient.sig d))) (row : Array UInt64) :
    Option (TamarinAlgebra.Term (TableAmbient.sig d)) :=
  SessionWire.node base acc (moveRow base.size acc.size row)

theorem fold_moved {d : Dictionary} (base : Array (TamarinAlgebra.Term d.sig)) :
    ∀ (L : List (Array UInt64)) (k : Nat) (acc : Array (TamarinAlgebra.Term (TableAmbient.sig d))),
      acc.size = k →
      (L.mapIdx (fun i => moveRow base.size (i + k))).foldlM (stepWith (SessionWire.node base)) acc =
        L.foldlM (stepWith (sessionNode base)) acc
  | [], _, _, _ => rfl
  | x :: L, k, acc, hk => by
    rw [List.mapIdx_cons, List.foldlM_cons, List.foldlM_cons]
    simp only [Nat.zero_add, stepWith, sessionNode, hk]
    cases SessionWire.node base acc (moveRow base.size k x) with
    | none => rfl
    | some v =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      have shift : (fun i => moveRow base.size (i + 1 + k)) = (fun i => moveRow base.size (i + (k + 1))) := by
        funext i
        rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [shift]
      exact fold_moved base L (k + 1) (acc.push v) (by simp [hk])

theorem extend_eq {d : Dictionary} (base : Array (TamarinAlgebra.Term d.sig)) (extra : Array (Array UInt64)) :
    SessionWire.extend base (TamarinAlgebra.Theory.moveRows base.size extra) =
      extra.toList.foldlM (stepWith (sessionNode base)) #[] := by
  unfold SessionWire.extend
  rw [← Array.foldlM_toList, moveRows_toList]
  exact fold_moved base extra.toList 0 #[] rfl

private theorem leaf_var' (d : Dictionary) (id : UInt64) (s : SortId) :
    SessionWire.leaf d 0 id (sortCode s) = some (.var ⟨id.toNat, s⟩) := by cases s <;> rfl

private theorem leaf_name (S : TamarinAlgebra.Theory.Signature) (id : UInt64) (s : SortId) :
    SessionWire.leaf (dictionary S) 1 id (sortCode s) = some (.atom (.inr (id.toNat, s))) := by
  cases s <;> simp [SessionWire.leaf, SessionWire.name, sortCode, sortOf, guard]

/-- On a table without names, the reader of the further rows of a call reads
them as `denote` does. -/
theorem sessionDecoder {S : TamarinAlgebra.Theory.Signature} (base : Array (TamarinAlgebra.Term (dictionary S).sig))
    (L : List (Array UInt64)) :
    Decoder S (sessionNode base) (fun x y => x = y) L (UInt64.size - base.size) where
  var acc id s _ fits := by
    refine ⟨.var ⟨id, s⟩, ?_, rfl⟩
    have e := leaf_var' (dictionary S) id.toUInt64 s
    rw [toNat_small fits] at e
    simp only [sessionNode, moveRow, show ((0 : UInt64) ≤ 1) = True from by decide, ite_true]
    simp [SessionWire.node, e]
  name acc id s _ fits _ := by
    refine ⟨.atom (.inr (id, s)), ?_, rfl⟩
    have e := leaf_name S id.toUInt64 s
    rw [toNat_small fits] at e
    simp only [sessionNode, moveRow, show ((1 : UInt64) ≤ 1) = True from by decide, ite_true]
    simp [SessionWire.node, e]
  app acc k wid cs xs ys y small hk hxs rxs happ := by
    rw [← aligned_eq rxs] at hxs
    have big : ¬ k ≤ 1 := by
      intro le
      have := UInt64.le_iff_toNat_le.mp le
      have := UInt64.le_iff_toNat_le.mp hk
      simp only [UInt64.reduceToNat] at *
      omega
    refine ⟨y, ?_, rfl⟩
    have moved : moveRow base.size acc.size (#[k, wid] ++ cs) =
        (k :: wid :: cs.toList.map (TamarinAlgebra.Theory.place base.size acc.size)).toArray := by
      simp [moveRow, big]
    have fetched : (cs.toList.map (TamarinAlgebra.Theory.place base.size acc.size)).mapM
        (fun i => SessionWire.fetch base acc i.toNat) = some ys := by
      rw [List.mapM_map]
      rw [show ((fun i => SessionWire.fetch base acc i.toNat) ∘ TamarinAlgebra.Theory.place base.size acc.size) =
          fun i => acc[i.toNat]? from funext (fetch_place rfl rfl (by omega))]
      exact hxs
    simp only [sessionNode, moved, SessionWire.node, List.toList_toArray, big, ite_false, fetched,
      Option.bind_eq_bind, Option.bind_some]
    exact happ

end TamarinAlgebra.Api
