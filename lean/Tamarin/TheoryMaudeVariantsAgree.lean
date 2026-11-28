import Tamarin.TheoryMaudeVariantsBridge
import Tamarin.TheoryMaudeVariantsShape

/-!
# The dictionary of a variant check agrees with the layout

A variant check on the table of a theory decodes the declarations of the
theory's signature, so its dictionary holds exactly the signature's symbols;
`layout` writes those same symbols, each at its own id, below the three list
wrappers. `agree_layout` is the `Agree` of `Tamarin.TheoryMaudeVariantsBridge`
for the two.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport TotalUnifyWire

private theorem guard_holds {c : Prop} [Decidable c] {u : Unit} (h : (guard c : Option Unit) = some u) : c := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem declarations_props (ws : List UInt64) {ds : List Whole.Decl}
    (h : Whole.declarations ws = some ds) :
    (∀ x ∈ ds, x.output ≤ 4 ∧ ∀ c ∈ x.inputs, c ≤ 4) ∧
      ds.Pairwise (fun a b => ¬ (a.kind = b.kind ∧ a.id = b.id)) := by
  induction ws using Whole.declarations.induct generalizing ds with
  | case1 => simp [Whole.declarations] at h; subst h; simp
  | case2 kind id arity output rest ih =>
    rw [Whole.declarations] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u1, g1, u2, g2, tail, ht, u3, g3, rfl⟩ := h
    have g1 := guard_holds g1
    have g3 := guard_holds g3
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at g1
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at g3
    obtain ⟨ihp, ihq⟩ := ih ht
    refine ⟨?_, List.Pairwise.cons ?_ ihq⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨g1.1.2, fun c hc => g1.2 c hc⟩
      · exact ihp x hx
    · intro b hb ⟨e1, e2⟩
      exact g3 b hb ⟨e1.symm, e2.symm⟩
  | case3 x h1 h2 =>
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, rest⟩⟩⟩⟩
    · exact (h1 rfl).elim
    · simp [Whole.declarations] at h
    · simp [Whole.declarations] at h
    · simp [Whole.declarations] at h
    · exact (h2 _ _ _ _ _ rfl).elim

private def idOk (sig : Theory.Signature) (x : Whole.Decl) : Prop :=
  (x.kind = 2 ∧ x.id.toNat < Theory.base.toNat + sig.free.size) ∨ (x.kind = 3 ∧ x.id.toNat < 1) ∨
    (x.kind = 4 ∧ x.id.toNat < Theory.base.toNat + sig.ac.toNat)

private def builtinOk (x : Whole.Decl) : Bool :=
  (x.kind == 2 && x.id < 16) || (x.kind == 3 && x.id == 0) || (x.kind == 4 && x.id < 16)

private theorem idOk_of_builtinOk {sig : Theory.Signature} {x : Whole.Decl} (h : builtinOk x) : idOk sig x := by
  simp only [builtinOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [idOk, Theory.base, UInt64.reduceToNat]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have := UInt64.lt_iff_toNat_lt.mp h2
    simp only [UInt64.reduceToNat] at this
    exact .inl ⟨h1, by omega⟩
  · exact .inr (.inl ⟨h1, by simp [h2]⟩)
  · have := UInt64.lt_iff_toNat_lt.mp h2
    simp only [UInt64.reduceToNat] at this
    exact .inr (.inr ⟨h1, by omega⟩)

private theorem uid_toNat {i : Nat} (h : i ≤ Theory.limit) : (Theory.base + i.toUInt64).toNat = 16 + i := by
  simp only [Theory.base, Theory.limit, Nat.toUInt64_eq] at h ⊢
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  simp only [UInt64.reduceToNat]
  omega

private theorem symbols_ids {sig : Theory.Signature} (valid : sig.valid) : ∀ x ∈ sig.symbols, idOk sig x := by
  simp only [Theory.Signature.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨_, size⟩, _⟩, acSize⟩ := valid
  intro x hx
  simp only [Theory.Signature.symbols, List.mem_append] at hx
  rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · apply idOk_of_builtinOk; revert x; cases sig.dh <;> decide
  · apply idOk_of_builtinOk; revert x; cases sig.xor <;> decide
  · apply idOk_of_builtinOk; revert x; cases sig.bp <;> decide
  · apply idOk_of_builtinOk; revert x; cases sig.mset <;> decide
  · apply idOk_of_builtinOk; revert x; cases sig.nat <;> decide
  · simp only [List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Array.length_toList] at hi
    refine .inl ⟨rfl, ?_⟩
    rw [uid_toNat (show i ≤ Theory.limit by simp only [Theory.limit] at *; omega)]
    simp only [Theory.base, UInt64.reduceToNat]
    omega
  · simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine .inr (.inr ⟨rfl, ?_⟩)
    rw [uid_toNat (show j ≤ Theory.limit by simp only [Theory.limit] at *; omega)]
    simp only [Theory.base, UInt64.reduceToNat]
    omega

private theorem getD_set_ne {α} (a : Array α) {i n : Nat} (v x : α) (h : i ≠ n) :
    (a.setIfInBounds i v).getD n x = a.getD n x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right h]

section Fold
variable {α β : Type} (p : β → Bool) (key : β → Nat) (val : β → α)

private def setFold (L : List β) (a : Array α) : Array α :=
  L.foldl (fun a d => if p d then a.setIfInBounds (key d) (val d) else a) a

private theorem setFold_size (L : List β) (a : Array α) : (setFold p key val L a).size = a.size := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih =>
    simp only [setFold, List.foldl_cons] at ih ⊢
    rw [ih]
    split <;> simp

private theorem setFold_miss {L : List β} {n : Nat} (none_ : ∀ d ∈ L, p d = true → key d ≠ n) (a : Array α) (x : α) :
    (setFold p key val L a).getD n x = a.getD n x := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih =>
    simp only [setFold, List.foldl_cons] at ih ⊢
    rw [ih (fun d' hd' => none_ d' (List.mem_cons_of_mem _ hd'))]
    split
    · next hp =>
      have hk := none_ d List.mem_cons_self hp
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_right hk]
    · rfl

private theorem setFold_hit {L : List β} {n : Nat} {v : α} (all : ∀ d ∈ L, p d = true → key d = n → val d = v)
    (a : Array α) (x : α) (hn : n < a.size) (h : a.getD n x = v ∨ ∃ d ∈ L, p d = true ∧ key d = n) :
    (setFold p key val L a).getD n x = v := by
  induction L generalizing a with
  | nil =>
    rcases h with h | ⟨_, hd, _⟩
    · exact h
    · cases hd
  | cons d L ih =>
    simp only [setFold, List.foldl_cons] at ih ⊢
    have all' := fun d' hd' => all d' (List.mem_cons_of_mem _ hd')
    by_cases hd : p d = true ∧ key d = n
    · apply ih all' _ (by split <;> simp [hn])
      left
      rw [ite_eq_left hd.1, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_left hd.2,
        ite_eq_left (hd.2 ▸ hn), Option.getD_some]
      exact all d List.mem_cons_self hd.1 hd.2
    · apply ih all' _ (by split <;> simp [hn])
      rcases h with h | ⟨d', hd', hp, hk⟩
      · left
        by_cases hp : p d = true
        · have hk : key d ≠ n := fun hk => hd ⟨hp, hk⟩
          rw [ite_eq_left hp, getD_set_ne _ _ _ hk]
          exact h
        · rw [ite_eq_right hp]
          exact h
      · rcases List.mem_cons.mp hd' with rfl | hd'
        · exact (hd ⟨hp, hk⟩).elim
        · exact .inr ⟨d', hd', hp, hk⟩

end Fold

private def tripleStep (x : Array (Array MS × MS) × Array MS × Array MS) (d : Whole.Decl) :
    Array (Array MS × MS) × Array MS × Array MS :=
  match d.kind with
  | 2 => (x.1.setIfInBounds d.id.toNat ((d.inputs.map msOfWire).toArray, msOfWire d.output), x.2.1, x.2.2)
  | 3 => (x.1, x.2.1.setIfInBounds d.id.toNat (msOfWire d.output), x.2.2)
  | _ => (x.1, x.2.1, x.2.2.setIfInBounds d.id.toNat (msOfWire d.output))

private theorem tripleFold (L : List Whole.Decl) (f : Array (Array MS × MS)) (c a : Array MS) :
    L.foldl tripleStep (f, c, a) =
      (setFold (fun d => d.kind == 2) (fun d => d.id.toNat)
          (fun d => ((d.inputs.map msOfWire).toArray, msOfWire d.output)) L f,
        setFold (fun d => d.kind == 3) (fun d => d.id.toNat) (fun d => msOfWire d.output) L c,
        setFold (fun d => d.kind != 2 && d.kind != 3) (fun d => d.id.toNat) (fun d => msOfWire d.output) L a) := by
  induction L generalizing f c a with
  | nil => rfl
  | cons d L ih =>
    simp only [List.foldl_cons, setFold] at ih ⊢
    rw [← ih]
    congr 1
    unfold tripleStep
    dsimp only
    split
    · next h => simp [h]
    · next h => simp [h]
    · next h2 h3 => simp [show ¬ d.kind = 2 from h2, show ¬ d.kind = 3 from h3]

private def okFold (sig : Theory.Signature) (k n : Nat) : Array Bool :=
  setFold (fun d : Whole.Decl => d.kind.toNat == k) (fun d => d.id.toNat) (fun _ => true) sig.symbols
    (Array.replicate n false)

private def fcFold (sig : Theory.Signature) : Array (Array MS × MS) × Array MS × Array MS :=
  sig.symbols.foldl tripleStep (Array.replicate (Theory.base.toNat + sig.free.size + 3) (#[], .msg),
    Array.replicate 1 .msg, Array.replicate (Theory.base.toNat + sig.ac.toNat) .msg)

private theorem layout_wrap (sig : Theory.Signature) : (layout sig).wrap = Theory.base.toNat + sig.free.size := rfl
private theorem layout_freeOk (sig : Theory.Signature) :
    (layout sig).freeOk = okFold sig 2 (Theory.base.toNat + sig.free.size) := rfl
private theorem layout_commOk (sig : Theory.Signature) : (layout sig).commOk = okFold sig 3 1 := rfl
private theorem layout_acOk (sig : Theory.Signature) :
    (layout sig).acOk = okFold sig 4 (Theory.base.toNat + sig.ac.toNat) := by
  simp [layout, okFold, setFold]
private theorem layout_comm (sig : Theory.Signature) : (layout sig).syms.comm = (fcFold sig).2.1 := rfl
private theorem layout_ac (sig : Theory.Signature) : (layout sig).syms.ac = (fcFold sig).2.2 := rfl
private theorem layout_free (sig : Theory.Signature) : (layout sig).syms.free =
    ((((fcFold sig).1.setIfInBounds (Theory.base.toNat + sig.free.size) (#[.top], .top)).setIfInBounds
      (Theory.base.toNat + sig.free.size + 1) (#[.top, .top], .top)).setIfInBounds
      (Theory.base.toNat + sig.free.size + 2) (#[], .top)) := by
  simp only [layout, fcFold]
  rfl

private theorem checkAt_symbols {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {family : Array (Array UInt64)}
    {d : TotalUnifyWire.Dictionary} {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {ms : List (Substitution (TableAmbient.sig d))}
    (h : checkAt sig nodes rules extra roots family = some ⟨d, rs, q, ms⟩) :
    sig.valid ∧ d.decls = sig.symbols := by
  let T : Theory.Table := { sig with nodes, rules }
  have hc : T.checkInput extra roots family = some ⟨d, rs, q, ms⟩ := by
    rw [← Theory.wire_check]
    exact h
  refine ⟨?_, Theory.input_symbols (Theory.checkInput_table hc)⟩
  unfold Theory.Table.checkInput at hc
  split at hc
  · assumption
  · cases hc

private theorem sort_msOfWire {c : UInt64} (h : c ≤ 4) : (msOfWire c).toSort = sortOf c := by
  have : c.toNat ≤ 4 := UInt64.le_iff_toNat_le.mp h
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
    rcases (show c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 3 ∨ c.toNat = 4 by omega) with h|h|h|h|h <;>
      simp [← UInt64.toNat_inj, h]
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem unique_of_pairwise {L : List Whole.Decl}
    (h : L.Pairwise fun a b => ¬ (a.kind = b.kind ∧ a.id = b.id)) {x y : Whole.Decl} (hx : x ∈ L) (hy : y ∈ L)
    (hk : x.kind = y.kind) (hi : x.id = y.id) : x = y := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.pairwise_cons.mp h with ⟨ha, hL⟩
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (ha y hy' ⟨hk, hi⟩).elim
    · exact (ha x hx' ⟨hk.symm, hi.symm⟩).elim
    · exact ih hL hx' hy'

private theorem decl_mem {L : List Whole.Decl} {k id : UInt64} {x : Whole.Decl} (h : decl L k id = some x) :
    x ∈ L ∧ x.kind = k ∧ x.id = id := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

private theorem ok_sound {sig : Theory.Signature} {k n f : Nat} {kw : UInt64} (hk : kw.toNat = k)
    (h : (okFold sig k n).getD f false = true) : f < UInt64.size ∧ (decl sig.symbols kw f.toUInt64).isSome := by
  by_cases hex : ∃ d ∈ sig.symbols, d.kind.toNat = k ∧ d.id.toNat = f
  · obtain ⟨d, hd, hdk, rfl⟩ := hex
    refine ⟨d.id.toNat_lt_size, List.find?_isSome.mpr ⟨d, hd, ?_⟩⟩
    have : d.kind = kw := UInt64.toNat_inj.mp (hdk.trans hk.symm)
    simp [this]
  · rw [okFold, setFold_miss _ _ _ (fun d hd hp hkey => hex ⟨d, hd, by simpa using hp, hkey⟩)] at h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split at h <;> simp at h

private theorem ok_complete {sig : Theory.Signature} {k n : Nat} {x : Whole.Decl} (hx : x ∈ sig.symbols)
    (hk : x.kind.toNat = k) (hn : x.id.toNat < n) : (okFold sig k n).getD x.id.toNat false = true :=
  setFold_hit _ _ _ (fun _ _ _ _ => rfl) _ _ (by simpa using hn) (.inr ⟨x, hx, by simpa using hk, rfl⟩)

/-- What the decoder guarantees about the symbols of a valid signature, and their ids. -/
private structure Facts (sig : Theory.Signature) : Prop where
  sorts : ∀ x ∈ sig.symbols, x.output ≤ 4 ∧ ∀ c ∈ x.inputs, c ≤ 4
  unique : ∀ x ∈ sig.symbols, ∀ y ∈ sig.symbols, x.kind = y.kind → x.id = y.id → x = y
  ids : ∀ x ∈ sig.symbols, idOk sig x

private theorem facts {sig : Theory.Signature} (valid : sig.valid) : Facts sig := by
  obtain ⟨sorts, pw⟩ := declarations_props _ (Theory.declarations_decode valid)
  exact ⟨sorts, fun _ hx _ hy hk hi => unique_of_pairwise pw hx hy hk hi, symbols_ids valid⟩

private theorem id_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

private theorem layout_agree {sig : Theory.Signature} (valid : sig.valid) :
    TheoryMaudeVariants.Agree ⟨sig.symbols, []⟩ (layout sig) := by
  have F := facts valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id x h
    obtain ⟨hx, hk, rfl⟩ := decl_mem h
    have hlt : x.id.toNat < Theory.base.toNat + sig.free.size := by
      rcases F.ids x hx with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
    have entry : (layout sig).syms.free.getD x.id.toNat (#[], .msg) =
        ((x.inputs.map msOfWire).toArray, msOfWire x.output) := by
      rw [layout_free, getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega), getD_set_ne _ _ _ (by omega),
        fcFold, tripleFold]
      refine setFold_hit _ _ _ ?_ _ _ (by simp; omega) (.inr ⟨x, hx, by simp [hk], rfl⟩)
      intro d hd hp hi
      simp only [beq_iff_eq] at hp
      rw [F.unique d hd x hx (hp.trans hk.symm) (id_eq_of_toNat hi)]
    refine ⟨hlt, ?_, ?_, ?_, ?_⟩
    · rw [layout_freeOk]
      exact ok_complete hx (by simp [hk]) hlt
    · simp [entry]
    · intro i
      have hi := (F.sorts x hx).2 _ (List.getElem_mem i.isLt)
      simp only [entry, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some, List.get_eq_getElem]
      exact sort_msOfWire hi
    · rw [entry]
      exact sort_msOfWire (F.sorts x hx).1
  · intro id x h
    obtain ⟨hx, hk, rfl⟩ := decl_mem h
    have hlt : x.id.toNat < 1 := by
      rcases F.ids x hx with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · rw [hk] at h; cases h
      · exact h
      · rw [hk] at h; cases h
    refine ⟨?_, ?_⟩
    · rw [layout_commOk]
      exact ok_complete hx (by simp [hk]) hlt
    · rw [layout_comm, fcFold, tripleFold]
      dsimp only
      rw [setFold_hit _ _ _ ?_ _ _ (by simp; omega) (.inr ⟨x, hx, by simp [hk], rfl⟩)]
      · exact sort_msOfWire (F.sorts x hx).1
      · intro d hd hp hi
        simp only [beq_iff_eq] at hp
        rw [F.unique d hd x hx (hp.trans hk.symm) (id_eq_of_toNat hi)]
  · intro id x h
    obtain ⟨hx, hk, rfl⟩ := decl_mem h
    have hlt : x.id.toNat < Theory.base.toNat + sig.ac.toNat := by
      rcases F.ids x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
      · exact h
    refine ⟨?_, ?_⟩
    · rw [layout_acOk]
      exact ok_complete hx (by simp [hk]) hlt
    · rw [layout_ac, fcFold, tripleFold]
      dsimp only
      rw [setFold_hit _ _ _ ?_ _ _ (by simp; omega) (.inr ⟨x, hx, by simp [hk], rfl⟩)]
      · exact sort_msOfWire (F.sorts x hx).1
      · intro d hd hp hi
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hp
        have hdk : d.kind = 4 := by
          rcases F.ids d hd with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact (hp.1 h).elim
          · exact (hp.2 h).elim
          · exact h
        rw [F.unique d hd x hx (hdk.trans hk.symm) (id_eq_of_toNat hi)]
  · intro f _ h
    rw [layout_freeOk] at h
    exact ok_sound rfl h
  · intro f h
    rw [layout_commOk] at h
    exact ok_sound rfl h
  · intro f h
    rw [layout_acOk] at h
    exact ok_sound rfl h

/-- The dictionary of an accepted variant check on the table of a theory agrees
with the layout of the theory's symbols. -/
theorem agree_layout {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {family : Array (Array UInt64)}
    {d : TotalUnifyWire.Dictionary} {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {ms : List (Substitution (TableAmbient.sig d))}
    (h : checkAt sig nodes rules extra roots family = some ⟨d, rs, q, ms⟩) :
    TheoryMaudeVariants.Agree d (MaudeVariantsExport.layout sig) := by
  obtain ⟨valid, hd⟩ := checkAt_symbols h
  have ag := layout_agree valid
  obtain ⟨decls, atoms⟩ := d
  cases hd
  exact ⟨ag.free, ag.comm, ag.ac, ag.free_ok, ag.comm_ok, ag.ac_ok⟩

end Tamarin.TheoryMaudeVariants
