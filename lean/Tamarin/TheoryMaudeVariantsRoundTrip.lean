import Tamarin.TheoryMaudeVariantsBridge
import Tamarin.TheoryMaudeVariantsShape

/-!
# The family of a reply of `answer`, read back

`encode` writes the bindings of the listed variants as rows; the check reads
them back (`checkAt`). `members_roundtrip`: there is one member per listed
variant, and the member's image of the query variable of binding `j`, through
`embT`, is the binding `j` of the variant with its slot `k` the variable
`base + k`.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport Rewriting TotalUnifyWire TableAmbient SessionWire

namespace RoundTrip

theorem sortOf_codeOfSort (s : SortId) : sortOf (codeOfSort s).toUInt64 = s := by
  cases s <;> decide

theorem codeOfSort_le (s : SortId) : (codeOfSort s).toUInt64 ≤ 4 := by
  cases s <;> decide

theorem codeOfSort_sortOf {c : Nat} (h : c ≤ 4) : codeOfSort (sortOf c.toUInt64) = c := by
  match c, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem mapM_mono {α β : Type} {f g : α → Option β} :
    ∀ (l : List α) (r : List β), l.mapM f = some r → (∀ x y, f x = some y → g x = some y) → l.mapM g = some r
  | [], r, h, _ => by simpa using h
  | x :: l, r, h, fg => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    exact ⟨y, fg x y hy, ys, mapM_mono l ys hys fg, rfl⟩

theorem mapM_index {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨len, each⟩ := mapM_index l ys hys
    refine ⟨by simp [len], fun i hi hr => ?_⟩
    cases i with
    | zero => exact hy
    | succ i => exact each i (by simpa using hi) (by simpa using hr)

variable {d : Dictionary}

theorem node_append {base : Array (Term d.sig)} {acc rest : Array (Term (sig d))} {row : Array UInt64}
    {t : Term (sig d)} (h : SessionWire.node base acc row = some t) : SessionWire.node base (acc ++ rest) row = some t := by
  unfold SessionWire.node at h ⊢
  split at h
  · next k id tail hrow =>
    split at h
    · next hk => rw [ite_eq_left hk]; exact h
    · next hk =>
      rw [ite_eq_right hk]
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨cs, hcs, happ⟩ := h
      exact ⟨cs, mapM_mono _ _ hcs fun _ _ hy => SessionVariantCheckWire.fetch_append hy, happ⟩
  · cases h

theorem extend_aux (base : Array (Term d.sig)) :
    ∀ (l : List (Array UInt64)) (acc out : Array (Term (sig d))),
      l.foldlM (fun acc r => do return acc.push (← SessionWire.node base acc r)) acc = some out →
      ∃ rest, out = acc ++ rest ∧ rest.size = l.length ∧
        ∀ k (hk : k < l.length), ∃ t, out[acc.size + k]? = some t ∧ SessionWire.node base out l[k] = some t
  | [], acc, out, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact ⟨#[], by simp [h], rfl, fun k hk => by simp at hk⟩
  | r :: l, acc, out, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨acc', ⟨t, ht, rfl⟩, hl⟩ := h
    obtain ⟨rest, rfl, hs, each⟩ := extend_aux base l _ _ hl
    refine ⟨#[t] ++ rest, by simp, by simp [hs, Nat.add_comm], fun k hk => ?_⟩
    cases k with
    | zero =>
      refine ⟨t, by rw [Array.getElem?_append_left (by simp)]; simp, ?_⟩
      have := node_append (rest := #[t] ++ rest) ht
      simpa using this
    | succ k =>
      obtain ⟨u, hu, hn⟩ := each k (by simpa using hk)
      refine ⟨u, ?_, hn⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hu

/-- The terms of the further rows: one per row, each the reading of its row
with all of them at hand. -/
theorem extend_spec {base : Array (Term d.sig)} {rows : Array (Array UInt64)} {M : Array (Term (sig d))}
    (h : extend base rows = some M) :
    M.size = rows.size ∧ ∀ k (hk : k < rows.size), ∃ t, M[k]? = some t ∧ SessionWire.node base M rows[k] = some t := by
  unfold extend at h
  rw [← Array.foldlM_toList] at h
  obtain ⟨rest, rfl, hs, each⟩ := extend_aux base rows.toList #[] _ h
  refine ⟨by simp [hs], fun k hk => ?_⟩
  obtain ⟨t, ht, hn⟩ := each k (by simpa using hk)
  exact ⟨t, by simpa using ht, by simpa using hn⟩

/-- A row as `Theory.moveRows` places it at index `k` of its block. -/
def mvRow (off k : Nat) (row : Array UInt64) : Array UInt64 :=
  match row.toList with
  | kind :: id :: children => if kind ≤ 1 then row else (kind :: id :: children.map (Theory.place off k)).toArray
  | _ => row

theorem moveRows_get? (off : Nat) (R : Array (Array UInt64)) (k : Nat) :
    (Theory.moveRows off R)[k]? = R[k]?.map (mvRow off k) := by
  simp only [Theory.moveRows, Array.getElem?_mapIdx]
  rfl

theorem node_var {base : Array (Term d.sig)} {M : Array (Term (sig d))} (off k : Nat) (id : UInt64) (s : SortId) :
    SessionWire.node base M (mvRow off k #[0, id, (codeOfSort s).toUInt64]) = some (.var ⟨id.toNat, s⟩) := by
  simp [mvRow, SessionWire.node, SessionWire.leaf, codeOfSort_le, sortOf_codeOfSort, guard]

theorem node_atom {base : Array (Term d.sig)} {M : Array (Term (sig d))} (off k : Nat) (id c : UInt64)
    (hc : c ≤ 4) :
    SessionWire.node base M (mvRow off k #[1, id, c]) = some (.atom (SessionWire.name d id (sortOf c))) := by
  simp [mvRow, SessionWire.node, SessionWire.leaf, hc, guard]

theorem node_app {base : Array (Term d.sig)} {M : Array (Term (sig d))} (off k : Nat) (kind id : UInt64)
    (hk : ¬ kind ≤ 1) (cs : Array UInt64) :
    SessionWire.node base M (mvRow off k (#[kind, id] ++ cs)) =
      ((cs.toList.map (Theory.place off k)).mapM fun i => fetch base M i.toNat).bind (SessionWire.app d kind id) := by
  simp [mvRow, SessionWire.node, hk]

theorem toNat_toUInt64 {n : Nat} (h : n < UInt64.size) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' h

theorem base_eq : base = 9223372036854775808 := by decide

theorem idLimit_eq : idLimit = 1099511627776 := by decide

/-- The rows `rows`, placed after `off` rows, are rows of `R`. -/
def Pre (R : Array (Array UInt64)) (off : Nat) (rows : Array (Array UInt64)) : Prop :=
  ∀ m (hm : m < rows.size), R[off + m]? = some rows[m]

theorem Pre.left {R : Array (Array UInt64)} {off : Nat} {a b : Array (Array UInt64)} (h : Pre R off (a ++ b)) :
    Pre R off a := fun m hm => by
  have := h m (by simp; omega)
  rw [this, Array.getElem_append_left hm]

theorem Pre.last {R : Array (Array UInt64)} {off : Nat} {rows : Array (Array UInt64)} {r : Array UInt64}
    (h : Pre R off (rows.push r)) : R[off + rows.size]? = some r ∧ off + rows.size < R.size := by
  have e := h rows.size (by simp)
  simp only [Array.getElem_push_eq] at e
  refine ⟨e, ?_⟩
  rcases Nat.lt_or_ge (off + rows.size) R.size with l | g
  · exact l
  · rw [Array.getElem?_eq_none g] at e; cases e

section Decode
variable {lay : Layout} {ts : Array (Term d.sig)} {R : Array (Array UInt64)}
  {M : Array (Term (sig d))}

/-- What the reading of the further rows `R` gives: each row read as
`Theory.moveRows` places it after the table rows `ts`. -/
def Reads (ts : Array (Term d.sig)) (R : Array (Array UInt64)) (M : Array (Term (sig d))) : Prop :=
  ts.size + R.size < UInt64.size ∧
    ∀ k (hk : k < R.size), ∃ t, M[k]? = some t ∧ SessionWire.node ts M (mvRow ts.size k R[k]) = some t

theorem Reads.at (rd : Reads ts R M) {k : Nat} {row : Array UInt64} (h : R[k]? = some row) :
    ∃ t, M[k]? = some t ∧ SessionWire.node ts M (mvRow ts.size k row) = some t := by
  have hk : k < R.size := by
    rcases Nat.lt_or_ge k R.size with l | g
    · exact l
    · rw [Array.getElem?_eq_none g] at h; cases h
  rw [Array.getElem?_eq_getElem hk, Option.some.injEq] at h
  subst h
  exact rd.2 k hk

theorem Reads.place (rd : Reads ts R M) {K : Nat} (hK : K ≤ R.size) {c : UInt64} (hc : c.toNat < K) :
    SessionWire.fetch ts M (Theory.place ts.size K c).toNat = M[c.toNat]? := by
  have e : (Theory.place ts.size K c).toNat = ts.size + c.toNat := by
    unfold Theory.place
    rw [Nat.min_eq_left (Nat.le_of_lt hc)]
    exact toNat_toUInt64 (by have := rd.1; omega)
  rw [e]
  unfold SessionWire.fetch
  rw [dite_eq_right_of_eq_false (by simp)]
  simp

theorem Reads.mapM (rd : Reads ts R M) {K : Nat} (hK : K ≤ R.size) :
    ∀ cs : List UInt64, (∀ c ∈ cs, c.toNat < K) →
      (cs.map (Theory.place ts.size K)).mapM (fun i => SessionWire.fetch ts M i.toNat) = cs.mapM fun c => M[c.toNat]?
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [rd.place hK (h c List.mem_cons_self), rd.mapM hK cs fun x hx => h x (List.mem_cons_of_mem _ hx)]

end Decode

section Emit
variable {lay : Layout} {ts : Array (Term d.sig)} {R : Array (Array UInt64)}
  {M : Array (Term (sig d))}

/-- The value of the slot `k` of a variant with slot sorts `vs`: the variable `base + k`. -/
def slotVal (lay : Layout) (vs : Array SortId) (k : Nat) : Term (Sig lay.syms) := .var ⟨base + k, vs.getD k .msg⟩

theorem Pre.pop {R : Array (Array UInt64)} {off : Nat} {rows : Array (Array UInt64)} {r : Array UInt64}
    (h : Pre R off (rows.push r)) : Pre R off rows := by
  rw [← Array.append_singleton] at h
  exact h.left

theorem symbol_some {k : UInt64} {f : Nat} (hlt : f < UInt64.size) (hdecl : (decl d.decls k f.toUInt64).isSome) :
    ∃ g : Symbol d.decls k, SessionWire.symbol d.decls k f.toUInt64 = some g ∧ g.val.toNat = f :=
  ⟨⟨f.toUInt64, hdecl⟩, by simp [SessionWire.symbol, hdecl], toNat_toUInt64 hlt⟩

theorem app_free (ag : Agree d lay) {ρ : Nat → Term (Sig lay.syms)} {f : Nat} (hw : f < lay.wrap)
    (hok : lay.freeOk.getD f false = true) {args : List (D lay.syms)} {tl : List (Term (sig d))}
    (hmap : tl.map (embT d lay) = args.map (Dag.eval ρ)) {t : Term (sig d)}
    (hn : SessionWire.app d 2 f.toUInt64 tl = some t) : embT d lay t = Dag.eval ρ (.free f args) := by
  obtain ⟨hlt, hdecl⟩ := ag.free_ok f hw hok
  obtain ⟨g, hs, hf⟩ := symbol_some hlt hdecl
  simp only [SessionWire.app, show ((2 : UInt64) == 2) = true from rfl, ite_true, hs, Option.bind_eq_bind,
    Option.bind_some] at hn
  subst hf
  split at hn
  · next h =>
    obtain rfl := Option.some.inj hn
    rw [embT_free (ag.arity g), Dag.eval_free]
    congr 1
    funext i
    have hi : i.val < tl.length := by
      have h1 : i.val < (Sig lay.syms).arity g.val.toNat := i.isLt
      have h2 : (Sig lay.syms).arity g.val.toNat = d.sig.arity g := ag.arity g
      have h3 : d.sig.arity g = (info g).inputs.length := rfl
      omega
    rw [← hmap, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · cases hn

theorem app_comm (ag : Agree d lay) {ρ : Nat → Term (Sig lay.syms)} {f : Nat}
    (hok : lay.commOk.getD f false = true) {a b : D lay.syms} {ta tb : Term (sig d)}
    (ha : embT d lay ta = Dag.eval ρ a) (hb : embT d lay tb = Dag.eval ρ b) {t : Term (sig d)}
    (hn : SessionWire.app d 3 f.toUInt64 [ta, tb] = some t) : embT d lay t = Dag.eval ρ (.comm f a b) := by
  obtain ⟨hlt, hdecl⟩ := ag.comm_ok f hok
  obtain ⟨g, hs, hf⟩ := symbol_some hlt hdecl
  simp only [SessionWire.app, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl,
    ite_true, hs, Option.bind_eq_bind, Option.bind_some] at hn
  subst hf
  obtain rfl := Option.some.inj hn
  rw [Dag.eval_comm, ← ha, ← hb]
  rfl

theorem embT_fold (g : Symbol d.decls 4) :
    ∀ (a : Term (sig d)) (as : List (Term (sig d))),
      embT d lay (ACRepresentation.fold (.inl g) a as) = ACRepresentation.fold g.val.toNat (embT d lay a) (as.map (embT d lay))
  | _, [] => rfl
  | a, b :: bs => by
    simp only [ACRepresentation.fold, List.map_cons]
    show Term.ac _ _ (embT d lay (ACRepresentation.fold (.inl g) b bs)) = _
    rw [embT_fold g b bs]

theorem app_ac (ag : Agree d lay) {ρ : Nat → Term (Sig lay.syms)} {f : Nat}
    (hok : lay.acOk.getD f false = true) {args : List (D lay.syms)} {tl : List (Term (sig d))}
    (hmap : tl.map (embT d lay) = args.map (Dag.eval ρ)) {t : Term (sig d)}
    (hn : SessionWire.app d 4 f.toUInt64 tl = some t) : embT d lay t = Dag.eval ρ (.ac f args) := by
  obtain ⟨hlt, hdecl⟩ := ag.ac_ok f hok
  obtain ⟨g, hs, hf⟩ := symbol_some hlt hdecl
  simp only [SessionWire.app, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl,
    show ((4 : UInt64) == 4) = true from rfl, ite_true, hs, Option.bind_eq_bind, Option.bind_some] at hn
  subst hf
  match tl, hn with
  | l :: r :: rs, hn =>
    obtain rfl := Option.some.inj hn
    rw [Dag.eval_ac, ← hmap]
    show Term.ac _ _ (embT d lay (ACRepresentation.fold (.inl g) r rs)) = _
    rw [embT_fold]
    rfl

end Emit

end RoundTrip

end Tamarin.TheoryMaudeVariants
