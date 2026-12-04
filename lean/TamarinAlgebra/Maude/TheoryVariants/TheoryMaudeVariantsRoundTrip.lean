import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsBridge
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsShape

/-!
# The family of a reply of `answer`, read back

`encode` writes the bindings of the listed variants as rows; the check reads
them back (`checkAt`). `members_roundtrip`: there is one member per listed
variant, and the member's image of the query variable of binding `j`, through
`embT`, is the binding `j` of the variant with its slot `k` the variable
`base + k`.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting TotalUnifyWire TableAmbient SessionWire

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

/-- The rows of the arguments of an application, written one after the other. -/
theorem fold_spec (vs : Array SortId) (off : Nat) (args : List (D lay.syms))
    (ih : ∀ x ∈ args, ∀ rows rows' c, emitD lay.wrap vs off x rows = some (rows', c) → cleanD lay x = true →
      (∀ k ∈ x.vars, k < vs.size) → Pre R off rows' →
      (∃ new, rows' = rows ++ new) ∧ c.toNat < off + rows'.size ∧
        ∃ t, M[c.toNat]? = some t ∧ embT d lay t = Dag.eval (slotVal lay vs) x) :
    ∀ (L : List {x // x ∈ args}) (rows rows' : Array (Array UInt64)) (cs cs' : Array UInt64),
      L.foldlM (fun acc y => (emitD lay.wrap vs off y.val acc.1).bind fun r => some (r.1, acc.2.push r.2))
        (rows, cs) = some (rows', cs') →
      (∀ y ∈ L, cleanD lay y.val = true) → (∀ y ∈ L, ∀ k ∈ y.val.vars, k < vs.size) → Pre R off rows' →
      (∃ new, rows' = rows ++ new) ∧ ∃ (ncs : Array UInt64) (tl : List (Term (sig d))), cs' = cs ++ ncs ∧
        ncs.toList.mapM (fun c => M[c.toNat]?) = some tl ∧
        tl.map (embT d lay) = L.map (fun y => Dag.eval (slotVal lay vs) y.val) ∧
        ∀ c ∈ ncs.toList, c.toNat < off + rows'.size
  | [], rows, rows', cs, cs', h, _, _, _ => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨#[], by simp⟩, #[], [], by simp, rfl, rfl, by simp⟩
  | y :: L, rows, rows', cs, cs', h, hc, hv, pre => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨acc, ⟨⟨r1, c1⟩, h1, rfl⟩, hl⟩ := h
    obtain ⟨⟨new2, rfl⟩, ncs, tl, rfl, hm, hmap, hlt⟩ := fold_spec vs off args ih L _ _ _ _ hl
      (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (fun z hz => hv z (List.mem_cons_of_mem _ hz)) pre
    obtain ⟨⟨new1, rfl⟩, lt1, t, ht, he⟩ := ih y.val y.property _ _ _ h1 (hc y List.mem_cons_self)
      (hv y List.mem_cons_self) pre.left
    refine ⟨⟨new1 ++ new2, by simp⟩, #[c1] ++ ncs, t :: tl, by simp, ?_, ?_, ?_⟩
    · rw [show (#[c1] ++ ncs).toList = c1 :: ncs.toList by simp, List.mapM_cons, ht]
      simp [hm]
    · simp [hmap, he]
    · intro c hc'
      simp only [Array.toList_append, List.mem_append] at hc'
      rcases hc' with hc' | hc'
      · simp only [List.mem_singleton] at hc'
        subst hc'
        simp only [Array.size_append] at lt1 ⊢
        omega
      · exact hlt c hc'

theorem push_ext {α : Type} (rows new : Array α) (r : α) : ∃ n, (rows ++ new).push r = rows ++ n :=
  ⟨new.push r, by rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]⟩

theorem small_code {a : Nat} (h : a % 8 ≤ 4) : (a % 8).toUInt64 ≤ 4 := by
  have : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 := by omega
  rcases this with e | e | e | e | e <;> rw [e] <;> decide

/-- The rows `emitD` writes for a clean binding, read back: the term at the
root's index is, through `embT`, the binding with its slot `k` the variable
`base + k`. -/
theorem emit_spec (rd : Reads ts R M) (ag : Agree d lay) (vs : Array SortId) (hvs : vs.size < idLimit)
    (off : Nat) (x : D lay.syms) :
    ∀ rows rows' c, emitD lay.wrap vs off x rows = some (rows', c) → cleanD lay x = true →
      (∀ k ∈ x.vars, k < vs.size) → Pre R off rows' →
      (∃ new, rows' = rows ++ new) ∧ c.toNat < off + rows'.size ∧
        ∃ t, M[c.toNat]? = some t ∧ embT d lay t = Dag.eval (slotVal lay vs) x := by
  have hu := rd.1
  have h64 : UInt64.size = 18446744073709551616 := rfl
  induction x using Dag.induct' with
  | var k =>
    intro rows rows' c h _ hv pre
    simp only [emitD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨e, lt⟩ := pre.last
    obtain ⟨t, ht, hn⟩ := rd.at e
    rw [node_var] at hn
    obtain rfl := Option.some.inj hn
    have hk : k < vs.size := hv k (by simp [Dag.vars])
    rw [toNat_toUInt64 (by omega)]
    refine ⟨⟨_, Array.push_eq_append⟩, by simp, _, ht, ?_⟩
    rw [Dag.eval_var, toNat_toUInt64 (by rw [base_eq]; rw [idLimit_eq] at hvs; omega)]
    rfl
  | atom a =>
    intro rows rows' c h hc _ pre
    simp only [emitD, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨e, lt⟩ := pre.last
    obtain ⟨t, ht, hn⟩ := rd.at e
    rw [node_atom _ _ _ _ (small_code hc.1)] at hn
    obtain rfl := Option.some.inj hn
    rw [toNat_toUInt64 (by omega)]
    refine ⟨⟨_, Array.push_eq_append⟩, by simp, _, ht, ?_⟩
    rw [Dag.eval_atom]
    simp only [embT]
    rw [atomArg, embAtom_name hc.2, codeOfSort_sortOf hc.1]
    congr 1
    exact Nat.div_add_mod a 8
  | free f args ih =>
    intro rows rows' c h hc hv pre
    simp only [emitD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, hg, ⟨rows1, cs⟩, hf, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hw, hok⟩, _⟩, hall⟩ := hc
    obtain ⟨e, lt⟩ := pre.last
    obtain ⟨⟨new, rfl⟩, ncs, tl, ecs, hm, hmap, hcs⟩ := fold_spec vs off args ih args.attach rows rows1 #[] cs hf
      (fun y _ => List.all_eq_true.mp hall ⟨y.val, y.property⟩ (List.mem_attach _ _))
      (fun y _ k hk => hv k (by rw [Dag.vars_free]; exact List.mem_flatMap.mpr ⟨y.val, y.property, hk⟩)) pre.pop
    simp only [Array.empty_append] at ecs
    subst ecs
    obtain ⟨t, ht, hn⟩ := rd.at e
    rw [node_app _ _ _ _ (by decide), rd.mapM (Nat.le_of_lt lt) _ hcs, hm, Option.bind_some] at hn
    rw [toNat_toUInt64 (by omega)]
    refine ⟨push_ext _ _ _, by simp, _, ht, ?_⟩
    exact app_free ag hw hok (by simpa using hmap) hn
  | comm f a b iha ihb =>
    intro rows rows' c h hc hv pre
    simp only [emitD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨⟨rows1, ca⟩, ha, ⟨rows2, cb⟩, hb, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [cleanD, Bool.and_eq_true] at hc
    obtain ⟨⟨hok, hca⟩, hcb⟩ := hc
    obtain ⟨e, lt⟩ := pre.last
    obtain ⟨⟨new2, rfl⟩, lt2, tb, htb, eb⟩ := ihb _ _ _ hb hcb
      (fun k hk => hv k (by simp [Dag.vars, hk])) pre.pop
    obtain ⟨⟨new1, rfl⟩, lt1, ta, hta, ea⟩ := iha _ _ _ ha hca
      (fun k hk => hv k (by simp [Dag.vars, hk])) pre.pop.left
    dsimp only at e lt2
    obtain ⟨t, ht, hn⟩ := rd.at e
    rw [show (#[3, f.toUInt64, ca, cb] : Array UInt64) = #[3, f.toUInt64] ++ #[ca, cb] from rfl,
      node_app _ _ _ _ (by decide)] at hn
    rw [rd.mapM (Nat.le_of_lt lt) _ (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      simp only [Array.size_append] at lt1 lt2 ⊢
      rcases hc with rfl | rfl <;> omega)] at hn
    simp only [List.mapM_cons, List.mapM_nil, hta, htb] at hn
    rw [toNat_toUInt64 (by omega)]
    obtain ⟨n, hn'⟩ := push_ext (rows ++ new1) new2 #[3, f.toUInt64, ca, cb]
    refine ⟨⟨new1 ++ n, by rw [hn', Array.append_assoc]⟩, by simp, _, ht, ?_⟩
    exact app_comm ag hok ea eb hn
  | ac f args ih =>
    intro rows rows' c h hc hv pre
    simp only [emitD, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨⟨rows1, cs⟩, hf, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hok, _⟩, hall⟩ := hc
    obtain ⟨e, lt⟩ := pre.last
    obtain ⟨⟨new, rfl⟩, ncs, tl, ecs, hm, hmap, hcs⟩ := fold_spec vs off args ih args.attach rows rows1 #[] cs hf
      (fun y _ => List.all_eq_true.mp hall ⟨y.val, y.property⟩ (List.mem_attach _ _))
      (fun y _ k hk => hv k (by rw [Dag.vars_ac]; exact List.mem_flatMap.mpr ⟨y.val, y.property, hk⟩)) pre.pop
    simp only [Array.empty_append] at ecs
    subst ecs
    obtain ⟨t, ht, hn⟩ := rd.at e
    rw [node_app _ _ _ _ (by decide), rd.mapM (Nat.le_of_lt lt) _ hcs, hm, Option.bind_some] at hn
    rw [toNat_toUInt64 (by omega)]
    refine ⟨push_ext _ _ _, by simp, _, ht, ?_⟩
    exact app_ac ag hok (by simpa using hmap) hn

theorem Pre.size {off : Nat} {rows : Array (Array UInt64)} (h : Pre R off rows) (hne : 0 < rows.size) :
    off + rows.size ≤ R.size := by
  have e := h (rows.size - 1) (by omega)
  rcases Nat.lt_or_ge (off + (rows.size - 1)) R.size with l | g
  · omega
  · rw [Array.getElem?_eq_none g] at e; cases e

/-- Two lists of the same length, related index by index. -/
def Both {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => P a b ∧ Both P as bs
  | _, _ => False

theorem Both.get {α β : Type} {P : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Both P as bs →
      as.length = bs.length ∧ ∀ i (h1 : i < as.length) (h2 : i < bs.length), P as[i] bs[i]
  | [], [], _ => ⟨rfl, fun i h => by simp at h⟩
  | a :: as, b :: bs, ⟨h, hs⟩ => by
    obtain ⟨len, each⟩ := Both.get hs
    refine ⟨by simp [len], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact h
    | succ i => exact each i (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The variable row of the binding `j` of a variant. -/
def varRow (qsorts : Array SortId) (qnames order : Array Nat) (j : Nat) : Array UInt64 :=
  #[0, (qnames.getD (order.getD j 0) 0).toUInt64, (codeOfSort (qsorts.getD (order.getD j 0) .msg)).toUInt64]

/-- The query variable of the binding `j`. -/
def qvar (qsorts : Array SortId) (qnames order : Array Nat) (j : Nat) : Variable :=
  ⟨qnames.getD (order.getD j 0) 0, qsorts.getD (order.getD j 0) .msg⟩

/-- A step of `encode` over the bindings of a variant. -/
def innerStep (wrap : Nat) (qsorts : Array SortId) (qnames order : Array Nat) (off : Nat) (v : Variant lay.syms)
    (x : Array (Array UInt64) × Array UInt64) (p : D lay.syms × Nat) :
    Option (Array (Array UInt64) × Array UInt64) :=
  (emitD wrap v.sorts off p.fst (x.fst.push (varRow qsorts qnames order p.snd))).bind fun r =>
    some (r.fst, x.snd ++ #[(off + (x.fst.push (varRow qsorts qnames order p.snd)).size - 1).toUInt64, r.snd])

/-- A step of `encode` over the variants. -/
def outerStep (wrap : Nat) (qsorts : Array SortId) (qnames order : Array Nat) (off : Nat)
    (x : Array (Array UInt64) × Array (Array UInt64)) (v : Variant lay.syms) :
    Option (Array (Array UInt64) × Array (Array UInt64)) :=
  (Array.foldlM (innerStep wrap qsorts qnames order off v) (x.fst, #[]) v.subst.zipIdx).bind fun r =>
    some (r.fst, x.snd.push r.snd)

theorem encode_eq (qsorts : Array SortId) (qnames order : Array Nat) (off : Nat) (out : Array (Variant lay.syms)) :
    encode lay.wrap qsorts qnames order off out =
      out.toList.foldlM (outerStep lay.wrap qsorts qnames order off) (#[], #[]) := by
  unfold encode
  rw [← Array.foldlM_toList]
  simp only [Option.bind_eq_bind, Option.pure_def]
  rfl

theorem inner_spec (rd : Reads ts R M) (ag : Agree d lay) (qsorts : Array SortId) (qnames order : Array Nat)
    (off : Nat) (v : Variant lay.syms) (hvs : v.sorts.size < idLimit) :
    ∀ (L : List (D lay.syms × Nat)) (more0 more1 : Array (Array UInt64)) (row0 row1 : Array UInt64),
      L.foldlM (innerStep lay.wrap qsorts qnames order off v) (more0, row0) = some (more1, row1) →
      (∀ p ∈ L, cleanD lay p.1 = true ∧ ∀ k ∈ p.1.vars, k < v.sorts.size) →
      (∀ p ∈ L, qnames.getD (order.getD p.2 0) 0 < UInt64.size) →
      Pre R off more1 →
      (∃ new, more1 = more0 ++ new) ∧ ∃ (new : Array UInt64) (eqs : Problem (sig d)), row1 = row0 ++ new ∧
        SessionWire.pairs ts M (new.toList.map (Theory.place ts.size R.size)) = some eqs ∧
        Both (fun e p => e.lhs = .var (qvar qsorts qnames order p.2) ∧
          embT d lay e.rhs = Dag.eval (slotVal lay v.sorts) p.1) eqs L
  | [], more0, more1, row0, row1, h, _, _, _ => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨#[], by simp⟩, #[], [], by simp, rfl, trivial⟩
  | (b, j) :: L, more0, more1, row0, row1, h, hc, hn, pre => by
    have hu := rd.1
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, innerStep,
      Option.some.injEq] at h
    obtain ⟨acc, ⟨⟨mb, cb⟩, hb, rfl⟩, hl⟩ := h
    dsimp only at hl
    obtain ⟨⟨new2, rfl⟩, rnew, eqs, rfl, hpairs, hall⟩ := inner_spec rd ag qsorts qnames order off v hvs L _ _ _ _ hl
      (fun p hp => hc p (List.mem_cons_of_mem _ hp)) (fun p hp => hn p (List.mem_cons_of_mem _ hp)) pre
    obtain ⟨hcb, hvb⟩ := hc (b, j) List.mem_cons_self
    obtain ⟨⟨new1, rfl⟩, ltb, t, ht, he⟩ := emit_spec rd ag v.sorts hvs off b _ _ _ hb hcb hvb pre.left
    have preA := (pre.left).left
    obtain ⟨e, lt⟩ := preA.last
    obtain ⟨tv, htv, hnv⟩ := rd.at e
    rw [varRow, node_var] at hnv
    obtain rfl := Option.some.inj hnv
    have sb := pre.left.size (by simp only [Array.size_append, Array.size_push]; omega)
    simp only [Array.size_append, Array.size_push] at sb ltb
    refine ⟨⟨#[varRow qsorts qnames order j] ++ new1 ++ new2, by simp only [Array.push_eq_append, Array.append_assoc]⟩, #[(off + (more0.push (varRow qsorts qnames order j)).size - 1).toUInt64, cb] ++ rnew,
      ⟨.var (qvar qsorts qnames order j), t⟩ :: eqs, by simp [Array.append_assoc], ?_, ?_⟩
    · have ex : (off + (more0.push (varRow qsorts qnames order j)).size - 1).toUInt64.toNat = off + more0.size := by
        rw [Array.size_push, toNat_toUInt64 (by omega)]
        omega
      rw [show (#[(off + (more0.push (varRow qsorts qnames order j)).size - 1).toUInt64, cb] ++ rnew).toList =
        (off + (more0.push (varRow qsorts qnames order j)).size - 1).toUInt64 :: cb :: rnew.toList by simp]
      simp only [List.map_cons, SessionWire.pairs]
      rw [rd.place (Nat.le_refl _) (by rw [ex]; omega), rd.place (Nat.le_refl _) (by omega), ex, htv, ht, hpairs]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      congr 3
      simp only [qvar]
      rw [toNat_toUInt64 (hn (b, j) List.mem_cons_self)]
    · exact ⟨⟨rfl, he⟩, hall⟩

/-- What a variant asks for its rows to read back. -/
def Fits (lay : Layout) (qnames order : Array Nat) (v : Variant lay.syms) : Prop :=
  v.sorts.size < idLimit ∧ (∀ b ∈ v.subst, cleanD lay b = true ∧ ∀ k ∈ b.vars, k < v.sorts.size) ∧
    ∀ j < v.subst.size, qnames.getD (order.getD j 0) 0 < UInt64.size

theorem outer_spec (rd : Reads ts R M) (ag : Agree d lay) (qsorts : Array SortId) (qnames order : Array Nat)
    (off : Nat) :
    ∀ (L : List (Variant lay.syms)) (more0 more1 fam0 fam1 : Array (Array UInt64)),
      L.foldlM (outerStep lay.wrap qsorts qnames order off) (more0, fam0) = some (more1, fam1) →
      (∀ v ∈ L, Fits lay qnames order v) → Pre R off more1 →
      (∃ new, more1 = more0 ++ new) ∧ ∃ nf : Array (Array UInt64), fam1 = fam0 ++ nf ∧ nf.size = L.length ∧
        ∀ i (h1 : i < L.length) (h2 : i < nf.size), ∃ eqs : Problem (sig d),
          SessionWire.pairs ts M (nf[i].toList.map (Theory.place ts.size R.size)) = some eqs ∧
          Both (fun e p => e.lhs = .var (qvar qsorts qnames order p.2) ∧
            embT d lay e.rhs = Dag.eval (slotVal lay L[i].sorts) p.1) eqs L[i].subst.toList.zipIdx
  | [], more0, more1, fam0, fam1, h, _, _ => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨#[], by simp⟩, #[], by simp, rfl, fun i h => by simp at h⟩
  | v :: L, more0, more1, fam0, fam1, h, hf, pre => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, outerStep,
      Option.some.injEq] at h
    obtain ⟨acc, ⟨⟨mA, rowA⟩, hin, rfl⟩, hl⟩ := h
    dsimp only at hl
    obtain ⟨⟨new2, rfl⟩, nf, rfl, hsize, each⟩ := outer_spec rd ag qsorts qnames order off L _ _ _ _ hl
      (fun w hw => hf w (List.mem_cons_of_mem _ hw)) pre
    obtain ⟨hvs, hcl, hnm⟩ := hf v List.mem_cons_self
    rw [← Array.foldlM_toList, Array.toList_zipIdx] at hin
    have mem : ∀ p ∈ v.subst.toList.zipIdx, p.1 ∈ v.subst ∧ p.2 < v.subst.size := by
      intro p hp
      have e := List.mem_zipIdx_iff_getElem?.mp hp
      have lt : p.2 < v.subst.toList.length := by
        rcases Nat.lt_or_ge p.2 v.subst.toList.length with l | g
        · exact l
        · rw [List.getElem?_eq_none g] at e; cases e
      refine ⟨?_, by simpa using lt⟩
      rw [List.getElem?_eq_getElem lt, Option.some.injEq] at e
      rw [← e, ← Array.mem_toList_iff]
      exact List.getElem_mem lt
    obtain ⟨⟨new1, rfl⟩, rnew, eqs, erow, hpairs, hboth⟩ := inner_spec rd ag qsorts qnames order off v hvs
      v.subst.toList.zipIdx _ _ _ _ hin (fun p hp => hcl p.1 (mem p hp).1)
      (fun p hp => hnm p.2 (mem p hp).2) pre.left
    simp only [Array.empty_append] at erow
    refine ⟨⟨new1 ++ new2, by simp [Array.append_assoc]⟩, #[rowA] ++ nf,
      by simp only [Array.push_eq_append, Array.append_assoc],
      by simp [hsize, Nat.add_comm], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact ⟨eqs, by simpa [erow] using hpairs, by simpa using hboth⟩
    | succ i =>
      obtain ⟨e2, hp2, hb2⟩ := each i (by simpa using h1) (by simpa [hsize] using h1)
      exact ⟨e2, by simpa using hp2, by simpa using hb2⟩

end Emit

theorem lookup_at {s : Signature} :
    ∀ (bs : List (Variable × Term s)) (j : Nat) (hj : j < bs.length) (w : Variable), bs[j].1 = w →
      (∀ k (hk : k < j), bs[k].1 ≠ w) → Substitution.lookupBinding bs w = bs[j].2
  | [], _, hj, _, _, _ => by simp at hj
  | (v, t) :: rest, 0, _, w, hw, _ => by
    simp only [List.getElem_cons_zero] at hw ⊢
    subst hw
    simp [Substitution.lookupBinding]
  | (v, t) :: rest, j + 1, hj, w, hw, earlier => by
    have h0 := earlier 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    simp only [List.getElem_cons_succ] at hw ⊢
    rw [Substitution.lookupBinding, ite_eq_right (fun e => h0 e.symm)]
    exact lookup_at rest j (by simpa using hj) w hw fun k hk => by
      have := earlier (k + 1) (by omega)
      simpa using this

theorem binding_some {s : Signature} {e : Equation s} {b : Variable × Term s}
    (h : (match e.lhs with
      | .var v => if e.rhs.checkSort v.sort then some (v, e.rhs) else none
      | _ => none) = some b) : ∃ v, e.lhs = .var v ∧ b = (v, e.rhs) := by
  split at h
  · next v hv =>
    split at h
    · exact ⟨v, hv, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- The image of a variable under the substitution `assign` makes of
equations: the right side of the first equation with that variable on the left. -/
theorem assign_image {s : Signature} {eqs : Problem s} {σ : Substitution s}
    (h : VariantCheckWire.assign eqs = some σ) {w : Variable} {j : Nat} (hj : j < eqs.length)
    (hw : eqs[j].lhs = .var w) (earlier : ∀ k (hk : k < j), eqs[k].lhs ≠ .var w) : σ.image w = eqs[j].rhs := by
  unfold VariantCheckWire.assign at h
  split at h
  · cases h
  · next bs hbs =>
    obtain rfl := Option.some.inj h
    unfold VariantCheckWire.bindings at hbs
    obtain ⟨len, each⟩ := mapM_index _ _ hbs
    have hj' : j < bs.length := by omega
    obtain ⟨v, hv, eb⟩ := binding_some (each j hj hj')
    rw [hw, Term.var.injEq] at hv
    subst hv
    show Substitution.lookupBinding bs w = _
    rw [lookup_at bs j hj' w (by rw [eb]) fun k hk => ?_, eb]
    obtain ⟨u, hu, ek⟩ := binding_some (each k (by omega) (by omega))
    rw [ek]
    intro e
    simp only at e
    subst e
    exact earlier k hk hu

end RoundTrip

open RoundTrip in
/-- The family `encode` writes, read back by the check: one member per listed
variant, whose image of the query variable of binding `j` is, through `embT`,
the binding `j` of the variant with its slot `k` the variable `base + k`. -/
theorem members_roundtrip {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {qsorts : Array SortId} {qnames order : Array Nat}
    {out : Array (MaudeVariants.Variant (MaudeVariantsExport.layout sig).syms)} {more family : Array (Array UInt64)}
    {d : TotalUnifyWire.Dictionary} {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {members : List (Substitution (TableAmbient.sig d))}
    (henc : encode (MaudeVariantsExport.layout sig).wrap qsorts qnames order extra.size out = some (more, family))
    (hdec : checkAt sig nodes rules (extra ++ more) roots family = some ⟨d, rs, q, members⟩)
    (small : (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size + (extra ++ more).size < UInt64.size)
    (ag : TheoryMaudeVariants.Agree d (MaudeVariantsExport.layout sig))
    (sizes : ∀ v ∈ out.toList, v.sorts.size < MaudeVariantsExport.idLimit)
    (fit : ∀ v ∈ out.toList, v.subst.size = order.size ∧
      ∀ b ∈ v.subst, cleanD (MaudeVariantsExport.layout sig) b = true ∧ ∀ k ∈ b.vars, k < v.sorts.size)
    (inj : ∀ j₁ j₂, j₁ < order.size → j₂ < order.size →
      (⟨qnames.getD (order.getD j₁ 0) 0, qsorts.getD (order.getD j₁ 0) .msg⟩ : Variable) =
        ⟨qnames.getD (order.getD j₂ 0) 0, qsorts.getD (order.getD j₂ 0) .msg⟩ → j₁ = j₂)
    (names : ∀ j < order.size, qnames.getD (order.getD j 0) 0 < UInt64.size) :
    members.length = out.size ∧ ∀ (i : Nat) (hi : i < out.size) (hm : i < members.length) (j : Nat)
      (hj : j < out[i].subst.size),
      EquivB (embT d (MaudeVariantsExport.layout sig)
          (members[i].image ⟨qnames.getD (order.getD j 0) 0, qsorts.getD (order.getD j 0) .msg⟩))
        (Dag.eval (fun k => .var ⟨base + k, out[i].sortFn k⟩) out[i].subst[j]) := by
  unfold checkAt SessionVariantCheckWire.input at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hdec
  obtain ⟨⟨d0, ts⟩, hg, rules0, hr, M, he, obs, ho, mem, hmem, heq⟩ := hdec
  simp only [Sigma.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  simp only [heq_eq_eq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  dsimp only at he hmem
  have tsize := SessionVariantCheckWire.graph_size hg
  obtain ⟨_, Mrows⟩ := extend_spec he
  have rd : Reads ts (extra ++ more) M := by
    refine ⟨by rw [tsize]; exact small, fun k hk => ?_⟩
    have hk' : k < (Theory.moveRows (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size
        (extra ++ more)).size := by simpa [Theory.moveRows] using hk
    obtain ⟨t, ht, hn⟩ := Mrows k hk'
    refine ⟨t, ht, ?_⟩
    have e := moveRows_get? (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size (extra ++ more) k
    rw [Array.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hk] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [tsize, ← e]
    exact hn
  rw [encode_eq] at henc
  have pre : Pre (extra ++ more) extra.size more := fun m hm => by
    rw [Array.getElem?_append_right (by omega)]
    simp [hm]
  obtain ⟨_, nf, hfam, hsize, each⟩ := outer_spec rd ag qsorts qnames order extra.size out.toList _ _ _ _ henc
    (fun v hv => ⟨sizes v hv, (fit v hv).2, fun j hj => names j (by rw [← (fit v hv).1]; exact hj)⟩) pre
  simp only [Array.empty_append] at hfam
  subst hfam
  obtain ⟨len, hrow⟩ := mapM_index _ _ hmem
  simp only [Array.length_toList, Array.size_map] at len hsize
  refine ⟨by rw [len, hsize], fun i hi hm j hj => ?_⟩
  have hrow := hrow i (by simp only [Array.length_toList, Array.size_map]; omega) hm
  obtain ⟨eqs, hp, hb⟩ := each i (by simpa using hi) (by omega)
  simp only [List.getElem_map, Array.getElem_toList, Array.toList_map, ← tsize] at hrow hp hb
  rw [hp, Option.bind_some] at hrow
  obtain ⟨blen, bget⟩ := Both.get hb
  simp only [List.length_zipIdx, Array.length_toList] at blen
  have hje : j < eqs.length := by omega
  have hjl : j < out[i].subst.toList.zipIdx.length := by simpa using hj
  have ord : out[i].subst.size = order.size := (fit out[i] (by simp)).1
  obtain ⟨lhs_j, rhs_j⟩ := bget j hje hjl
  simp only [List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add] at lhs_j rhs_j
  have img := assign_image hrow hje lhs_j fun k hk => by
    obtain ⟨lk, _⟩ := bget k (by omega) (by simp; omega)
    simp only [List.getElem_zipIdx, Nat.zero_add] at lk
    rw [lk]
    intro e
    have := inj k j (by omega) (by omega) (Term.var.inj e)
    omega
  show EquivB (embT d0 (layout sig) (mem[i].image (qvar qsorts qnames order j))) _
  rw [img, rhs_j]
  exact EquivB.refl _

end TamarinAlgebra.TheoryMaudeVariants
