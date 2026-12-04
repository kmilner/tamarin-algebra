import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsBridge
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsShape
import TamarinAlgebra.Maude.TheoryVariants.TheoryMaudeVariantsPre

/-!
# The two decoders of `answer` agree

`answer` reads the rows of a call twice: with the generator's decoder
(`decodeRows`, a variable `x<id>` of sort code `c` as the slot `8 * id + c`)
and with the decoder of the variant check (`SessionVariantCheckWire.input`).
Where both read a row, the generator's dag at the raw variables is the check's
term through `embT`, and the dag is clean and well formed over slots with a
sort code and a small identifier.
-/
namespace TamarinAlgebra.TheoryMaudeVariants
open TamarinAlgebra MaudeUnify MaudeVariants MaudeVariantsExport Rewriting TotalUnifyWire

/-- The variable of the raw slot `8 * id + c` of a decoded row: `x<id>` of sort code `c`. -/
def rawVarOf (s : Nat) : Variable := ⟨s / 8, (sortOfCode (s % 8)).getD .msg⟩

section Rows
variable {d : Dictionary} {lay : Layout}

/-- A dag of the generator and a term of the check read from the same row. -/
def RowAgree (d : Dictionary) (lay : Layout) (g : D lay.syms) (u : Term (TableAmbient.sig d)) : Prop :=
  Dag.eval (fun s => .var (rawVarOf s)) g = embT d lay u ∧ cleanD lay g = true ∧ g.Wf ∧
    ∀ s ∈ g.vars, s % 8 ≤ 4 ∧ s / 8 < idLimit

/-- A row as the check reads it after `Theory.moveRows`: the children of an
application through `pl`. -/
def moved (pl : UInt64 → UInt64) : List UInt64 → List UInt64
  | k :: id :: cs => if k ≤ 1 then k :: id :: cs else k :: id :: cs.map pl
  | l => l

private theorem code_cases {c : UInt64} (h : c ≤ 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
  have h' : c.toNat ≤ 4 := UInt64.le_iff_toNat_le.mp h
  have e : c = (c.toNat : Nat).toUInt64 := by simp
  rcases (by omega : c.toNat = 0 ∨ c.toNat = 1 ∨ c.toNat = 2 ∨ c.toNat = 3 ∨ c.toNat = 4) with
    h0 | h0 | h0 | h0 | h0 <;> rw [e, h0] <;> simp

private theorem code_facts {c : UInt64} (h : c ≤ 4) :
    c.toNat ≤ 4 ∧ (sortOfCode c.toNat).getD .msg = sortOf c ∧ codeOfSort (sortOf c) = c.toNat := by
  rcases code_cases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem guard_some {c : Prop} [Decidable c] {u : Unit} (h : (guard c : Option Unit) = some u) : c := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem mapM_two {α β : Type} {f : α → Option β} {x y : α} {l r : β}
    (h : [x, y].mapM f = some [l, r]) : f x = some l ∧ f y = some r := by
  cases hx : f x <;> cases hy : f y <;> simp_all

private theorem mapM_both {done : Array (D lay.syms)} {look : UInt64 → Option (Term (TableAmbient.sig d))}
    {pl : UInt64 → UInt64} (each : ∀ r g u, done[r.toNat]? = some g → look (pl r) = some u → RowAgree d lay g u) :
    ∀ (cs : List UInt64) (gs : List (D lay.syms)) (us : List (Term (TableAmbient.sig d))),
      cs.mapM (fun r => done[r.toNat]?) = some gs → (cs.map pl).mapM look = some us → Both (RowAgree d lay) gs us
  | [], gs, us, hg, hu => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq, List.map_nil] at hg hu
    subst hg; subst hu; exact .nil
  | r :: cs, gs, us, hg, hu => by
    simp only [List.mapM_cons, List.map_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hg hu
    obtain ⟨g, hg1, gs', hg2, rfl⟩ := hg
    obtain ⟨u, hu1, us', hu2, rfl⟩ := hu
    exact .cons (each r g u hg1 hu1) (mapM_both each cs gs' us' hg2 hu2)

private theorem both_eval {gs : List (D lay.syms)} {us : List (Term (TableAmbient.sig d))}
    (h : Both (RowAgree d lay) gs us) : gs.map (Dag.eval fun s => .var (rawVarOf s)) = us.map (embT d lay) := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.map_cons, hab.1, ih]

private theorem both_facts {gs : List (D lay.syms)} {us : List (Term (TableAmbient.sig d))}
    (h : Both (RowAgree d lay) gs us) :
    ∀ g ∈ gs, cleanD lay g = true ∧ g.Wf ∧ ∀ s ∈ g.vars, s % 8 ≤ 4 ∧ s / 8 < idLimit := by
  induction h with
  | nil => intro g hg; cases hg
  | cons hab _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hab.2
    · exact ih g hg

private theorem embT_fold (f : Symbol d.decls 4) : ∀ (t : Term (TableAmbient.sig d)) (ts : List (Term (TableAmbient.sig d))),
    embT d lay (ACRepresentation.fold (.inl f) t ts) =
      ACRepresentation.fold (sig := Sig lay.syms) f.val.toNat (embT d lay t) (ts.map (embT d lay))
  | t, [] => rfl
  | t, u :: us => by simp only [ACRepresentation.fold, List.map_cons, embT, embT_fold f u us]

private theorem app_inv {k id : UInt64} {cs : List (Term (TableAmbient.sig d))} {u : Term (TableAmbient.sig d)}
    (h : SessionWire.app d k id cs = some u) :
    (k = 2 ∧ ∃ (hd : (decl d.decls 2 id).isSome) (hl : cs.length = d.sig.arity ⟨id, hd⟩),
      u = .free (.inl ⟨id, hd⟩) fun i => cs.get ⟨i.val, hl.symm ▸ i.isLt⟩) ∨
    (k = 3 ∧ ∃ (hd : (decl d.decls 3 id).isSome) (l r : Term (TableAmbient.sig d)), cs = [l, r] ∧ u = .comm (.inl ⟨id, hd⟩) l r) ∨
    (k = 4 ∧ ∃ (hd : (decl d.decls 4 id).isSome) (l r : Term (TableAmbient.sig d)) (rs : List _), cs = l :: r :: rs ∧
      u = .ac (.inl ⟨id, hd⟩) l (ACRepresentation.fold (.inl ⟨id, hd⟩) r rs)) := by
  unfold SessionWire.app at h
  by_cases h2 : k = 2
  · subst h2
    simp only [SessionWire.symbol, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
    by_cases hd : (decl d.decls 2 id).isSome
    · simp only [hd, ↓reduceDIte, Option.bind_some] at h
      by_cases hl : cs.length = d.sig.arity ⟨id, hd⟩
      · simp only [hl, ↓reduceDIte, Option.pure_def, Option.some.injEq] at h
        exact .inl ⟨rfl, hd, hl, h.symm⟩
      · simp [hl] at h
    · simp [hd] at h
  · by_cases h3 : k = 3
    · subst h3
      simp only [SessionWire.symbol, show ((3 : UInt64) == 2) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
      by_cases hd : (decl d.decls 3 id).isSome
      · simp only [hd, ↓reduceDIte, Option.bind_some] at h
        match cs, h with
        | [l, r], h =>
          simp only [Option.pure_def, Option.some.injEq] at h
          exact .inr (.inl ⟨rfl, hd, l, r, rfl, h.symm⟩)
      · simp [hd] at h
    · by_cases h4 : k = 4
      · subst h4
        simp only [SessionWire.symbol, show ((4 : UInt64) == 2) = false from rfl,
          show ((4 : UInt64) == 3) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at h
        by_cases hd : (decl d.decls 4 id).isSome
        · simp only [hd, ↓reduceDIte, Option.bind_some] at h
          match cs, h with
          | l :: r :: rs, h =>
            simp only [Option.pure_def, Option.some.injEq] at h
            exact .inr (.inr ⟨rfl, hd, l, r, rs, rfl, h.symm⟩)
        · simp [hd] at h
      · simp [h2, h3, h4] at h

theorem row_agree (ag : Agree d lay) {base : Array (Term d.sig)} {more : Array (Term (TableAmbient.sig d))}
    {done : Array (D lay.syms)} {pl : UInt64 → UInt64} {rowG rowC : Array UInt64} {g : D lay.syms}
    {u : Term (TableAmbient.sig d)} (hrow : rowC.toList = moved pl rowG.toList)
    (hg : decodeRow lay done rowG = some g) (hu : SessionWire.node base more rowC = some u)
    (each : ∀ r g' u', done[r.toNat]? = some g' → SessionWire.fetch base more (pl r).toNat = some u' →
      RowAgree d lay g' u') :
    RowAgree d lay g u := by
  unfold decodeRow at hg
  split at hg
  · next id c heq =>
    rw [heq] at hrow
    simp only [moved, show (0 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
    unfold SessionWire.node at hu
    rw [hrow] at hu
    simp only [show (0 : UInt64) ≤ 1 from by decide, ↓reduceIte, SessionWire.leaf] at hu
    by_cases hc : c ≤ 4
    · by_cases hi : id.toNat < idLimit
      · simp only [hc, hi, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hg
        simp [hc, guard] at hu
        subst hg; subst hu
        obtain ⟨c4, s1, _⟩ := code_facts hc
        refine ⟨?_, by simp [cleanD], by simp [Dag.Wf], ?_⟩
        · simp only [Dag.eval_var, embT, rawVarOf]
          rw [show (8 * id.toNat + c.toNat) / 8 = id.toNat by omega,
            show (8 * id.toNat + c.toNat) % 8 = c.toNat by omega, s1]
        · intro s hs
          simp only [Dag.vars, List.mem_singleton] at hs
          subst hs
          omega
      · simp [hi] at hg
    · simp [hc] at hg
  · next k c heq =>
    rw [heq] at hrow
    simp only [moved, show (1 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
    unfold SessionWire.node at hu
    rw [hrow] at hu
    simp only [show (1 : UInt64) ≤ 1 from by decide, ↓reduceIte, SessionWire.leaf] at hu
    by_cases hc : c ≤ 4
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hg
      simp [hc, guard] at hu
      subst hg; subst hu
      obtain ⟨c4, _, s2⟩ := code_facts hc
      have hk := k.toNat_lt_size
      refine ⟨?_, ?_, by simp [Dag.Wf], by simp [Dag.vars]⟩
      · have e := embAtom_name (d := d) hk (sortOf c)
        simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat, s2] at e
        simp only [Dag.eval_atom, embT, e, atomOf]
      · simp only [cleanD, atomOf, Bool.and_eq_true, decide_eq_true_eq]
        omega
    · simp [hc] at hg
  · next id cs heq =>
    rw [heq] at hrow
    simp only [moved, show ¬ (2 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
    unfold SessionWire.node at hu
    rw [hrow] at hu
    simp only [show ¬ (2 : UInt64) ≤ 1 from by decide, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨us, hus, happ⟩ := hu
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨_, hgd, gs, hgs, rfl⟩ := hg
    have hgd := guard_some hgd
    simp only [Bool.and_eq_true, beq_iff_eq] at hgd
    have hb := mapM_both each cs gs us hgs hus
    rcases app_inv happ with ⟨-, hd, hl, rfl⟩ | ⟨h3, -⟩ | ⟨h4, -⟩
    · have ar := ag.arity ⟨id, hd⟩
      have hw := (ag.free id (info (⟨id, hd⟩ : Symbol d.decls 2)) (decl_info (⟨id, hd⟩ : Symbol d.decls 2))).1
      have len := hb.length
      have facts := both_facts hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [embT_free ar, Dag.eval_free, both_eval hb]
        congr 1
        funext i
        have hi : i.val < us.length := by rw [hl]; exact ar ▸ i.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
        rfl
      · simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
        exact ⟨⟨⟨hw, hgd.1⟩, by rw [len, hl]; exact ar.symm⟩, fun x _ => (facts x.1 x.2).1⟩
      · unfold Dag.Wf
        exact ⟨by rw [len, hl]; exact ar.symm, fun x hx => (facts x hx).2.1⟩
      · intro s hs
        rw [Dag.vars_free, List.mem_flatMap] at hs
        obtain ⟨x, hx, hs⟩ := hs
        exact (facts x hx).2.2 s hs
    · cases h3
    · cases h4
  · next id a b heq =>
    rw [heq] at hrow
    simp only [moved, show ¬ (3 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
    unfold SessionWire.node at hu
    rw [hrow] at hu
    simp only [show ¬ (3 : UInt64) ≤ 1 from by decide, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨us, hus, happ⟩ := hu
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨_, hgd, ga, hga, gb, hgb, rfl⟩ := hg
    have hgd := guard_some hgd
    rcases app_inv happ with ⟨h2, -⟩ | ⟨-, hd, l, r, rfl, rfl⟩ | ⟨h4, -⟩
    · cases h2
    · simp only [List.map_cons, List.map_nil] at hus
      obtain ⟨hl', hr'⟩ := mapM_two hus
      have ra := each a ga l hga hl'
      have rb := each b gb r hgb hr'
      refine ⟨?_, ?_, by unfold Dag.Wf; exact ⟨ra.2.2.1, rb.2.2.1⟩, ?_⟩
      · simp only [Dag.eval_comm, embT, ra.1, rb.1]
      · simp only [cleanD, Bool.and_eq_true]
        exact ⟨⟨hgd, ra.2.1⟩, rb.2.1⟩
      · intro s hs
        simp only [Dag.vars, List.mem_append] at hs
        rcases hs with hs | hs
        · exact ra.2.2.2 s hs
        · exact rb.2.2.2 s hs
    · cases h4
  · next id cs heq =>
    rw [heq] at hrow
    simp only [moved, show ¬ (4 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
    unfold SessionWire.node at hu
    rw [hrow] at hu
    simp only [show ¬ (4 : UInt64) ≤ 1 from by decide, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨us, hus, happ⟩ := hu
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨_, hgd, gs, hgs, rfl⟩ := hg
    have hgd := guard_some hgd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgd
    have hb := mapM_both each cs gs us hgs hus
    rcases app_inv happ with ⟨h2, -⟩ | ⟨h3, -⟩ | ⟨-, hd, l, r, rs, rfl, rfl⟩
    · cases h2
    · cases h3
    · have len := hb.length
      simp only [List.length_cons] at len
      have facts := both_facts hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Dag.eval_ac, both_eval hb]
        simp only [embT, List.map_cons, Dag.product, ACRepresentation.fold]
        rw [embT_fold]
      · simp only [cleanD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨hgd.1, by omega⟩, fun x _ => (facts x.1 x.2).1⟩
      · unfold Dag.Wf
        exact ⟨by omega, fun x hx => (facts x hx).2.1⟩
      · intro s hs
        rw [Dag.vars_ac, List.mem_flatMap] at hs
        obtain ⟨x, hx, hs⟩ := hs
        exact (facts x hx).2.2 s hs
  · next cs heq =>
    exfalso
    rw [heq] at hrow
    unfold SessionWire.node at hu
    match cs, hrow with
    | [], hrow => rw [hrow] at hu; cases hu
    | id :: cs, hrow =>
      simp only [moved, show ¬ (5 : UInt64) ≤ 1 from by decide, ↓reduceIte] at hrow
      rw [hrow] at hu
      simp only [show ¬ (5 : UInt64) ≤ 1 from by decide, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hu
      obtain ⟨us, _, happ⟩ := hu
      rcases app_inv happ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · cases hg

/-! ### The table rows, read by `TotalUnifyWire.node` -/

private theorem resolve_val {ds} {k id : UInt64} {f : Symbol ds k}
    (h : (if h : (decl ds k id).isSome then some ⟨id, h⟩ else none : Option (Symbol ds k)) = some f) :
    f.val = id := by
  split at h
  · cases h; rfl
  · cases h

private theorem atom_val {id : UInt64} {s : SortId} {a : d.sig.Atom}
    (h : (if h : (id, s) ∈ d.atoms then some ⟨(id, s), h⟩ else none : Option d.sig.Atom) = some a) :
    a.val = (id, s) := by
  split at h
  · cases h; rfl
  · cases h

private theorem lift_fold (f : d.sig.ACSym) : ∀ (t : Term d.sig) (ts : List (Term d.sig)),
    TableAmbient.liftTerm (ACRepresentation.fold f t ts) =
      ACRepresentation.fold (sig := TableAmbient.sig d) (.inl f) (TableAmbient.liftTerm t)
        (ts.map TableAmbient.liftTerm)
  | t, [] => rfl
  | t, u :: us => by
    show Term.ac (sig := TableAmbient.sig d) (Sum.inl f) (TableAmbient.liftTerm t) (TableAmbient.liftTerm (ACRepresentation.fold f u us)) = _
    rw [lift_fold f u us]
    rfl

private theorem leaf_lift {k id arg : UInt64} {t : Term d.sig} (h : TotalUnifyWire.leaf d k id arg = some t) :
    SessionWire.leaf d k id arg = some (TableAmbient.liftTerm t) := by
  unfold TotalUnifyWire.leaf at h
  unfold SessionWire.leaf
  by_cases ha : arg ≤ 4
  · simp only [ha, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h ⊢
    by_cases k0 : (k == 0) = true
    · simp only [k0, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; rfl
    · simp only [k0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases k1 : (k == 1) = true
      · simp only [k1, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
        obtain ⟨a, hat, rfl⟩ := h
        have e := atom_val hat
        obtain ⟨⟨i, s⟩, hm⟩ := a
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [SessionWire.name, dite_eq_left hm]
        rfl
      · simp [k1] at h
  · simp [ha, guard, failure] at h

private theorem app_lift {k id : UInt64} {cs : List (Term d.sig)} {t : Term d.sig}
    (h : TotalUnifyWire.app d k id cs = some t) :
    SessionWire.app d k id (cs.map TableAmbient.liftTerm) = some (TableAmbient.liftTerm t) := by
  unfold TotalUnifyWire.app at h
  unfold SessionWire.app
  by_cases h2 : (k == 2) = true
  · simp only [h2, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨f, hf, h⟩ := h
    have e := resolve_val hf
    obtain ⟨f, hd⟩ := f
    simp only at e
    subst e
    refine ⟨⟨f, hd⟩, by simp [SessionWire.symbol, hd], ?_⟩
    by_cases hl : cs.length = d.sig.arity ⟨f, hd⟩
    · simp only [hl, ↓reduceDIte, Option.pure_def, Option.some.injEq] at h
      subst h
      simp only [List.length_map, hl, ↓reduceDIte, Option.pure_def, Option.some.injEq]
      simp only [TableAmbient.liftTerm, SignatureExtension.embed, List.get_eq_getElem, List.getElem_map]
    · simp [hl] at h
  · by_cases h3 : (k == 3) = true
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨f, hf, h⟩ := h
      have e := resolve_val hf
      obtain ⟨f, hd⟩ := f
      simp only at e
      subst e
      refine ⟨⟨f, hd⟩, by simp [SessionWire.symbol, hd], ?_⟩
      match cs, h with
      | [l, r], h =>
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        rfl
    · by_cases h4 : (k == 4) = true
      · simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨f, hf, h⟩ := h
        have e := resolve_val hf
        obtain ⟨f, hd⟩ := f
        simp only at e
        subst e
        refine ⟨⟨f, hd⟩, by simp [SessionWire.symbol, hd], ?_⟩
        match cs, h with
        | l :: r :: rs, h =>
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          simp only [List.map_cons, Option.pure_def, Option.some.injEq]
          show _ = Term.ac _ _ (TableAmbient.liftTerm _)
          rw [lift_fold]
          rfl
      · simp [h2, h3, h4] at h

/-- A table row as the check reads it, lifted, is the row as the further rows are read. -/
theorem node_lift {prior : Array (Term d.sig)} {row : Array UInt64} {t : Term d.sig}
    (h : TotalUnifyWire.node d prior row = some t) :
    SessionWire.node prior #[] row = some (TableAmbient.liftTerm t) := by
  unfold TotalUnifyWire.node at h
  unfold SessionWire.node
  split at h
  · next k id tail heq =>
    rw [heq]
    simp only at h ⊢
    split at h
    · next hk =>
      simp only [hk, ↓reduceIte] at h ⊢
      split at h
      · next arg _ => exact leaf_lift h
      · cases h
    · next hk =>
      simp only [hk, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨cs, hcs, h⟩ := h
      refine ⟨cs.map TableAmbient.liftTerm, ?_, app_lift h⟩
      clear h heq
      induction tail generalizing cs with
      | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hcs ⊢; subst hcs; rfl
      | cons x xs ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hcs ⊢
        obtain ⟨c, hc, cs', hcs', rfl⟩ := hcs
        refine ⟨TableAmbient.liftTerm c, ?_, cs'.map TableAmbient.liftTerm, ih cs' hcs', rfl⟩
        have lt : x.toNat < prior.size := by
          rcases Nat.lt_or_ge x.toNat prior.size with l | g
          · exact l
          · rw [Array.getElem?_eq_none g] at hc; cases hc
        rw [Array.getElem?_eq_getElem lt] at hc
        cases hc
        simp only [SessionWire.fetch, lt, ↓reduceDIte]
  · cases h

/-! ### Blocks of rows -/

private theorem fold2 {α β γ δ : Type} (fG : Array α → γ → Option α) (fC : Array β → δ → Option β)
    (P : Array α → Array β → Prop) (R : Nat → γ → δ → Prop)
    (step : ∀ aG aC x y g c, P aG aC → R aG.size x y → fG aG x = some g → fC aC y = some c →
      P (aG.push g) (aC.push c)) :
    ∀ (lG : List γ) (lC : List δ) (aG : Array α) (aC : Array β) (oG : Array α) (oC : Array β),
      lG.length = lC.length → (∀ i (h1 : i < lG.length) (h2 : i < lC.length), R (aG.size + i) lG[i] lC[i]) →
      P aG aC → lG.foldlM (fun acc r => (fG acc r).map acc.push) aG = some oG →
      lC.foldlM (fun acc r => do return acc.push (← fC acc r)) aC = some oC → P oG oC
  | [], [], aG, aC, oG, oC, _, _, hp, hg, hc => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hg hc
    subst hg; subst hc; exact hp
  | x :: xs, y :: ys, aG, aC, oG, oC, hl, hr, hp, hg, hc => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hg hc
    obtain ⟨_, ⟨g, hg1, rfl⟩, hg2⟩ := hg
    obtain ⟨_, ⟨c, hc1, rfl⟩, hc2⟩ := hc
    have r0 := hr 0 (by simp) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at r0
    refine fold2 fG fC P R step xs ys _ _ oG oC (by simpa using hl) (fun i h1 h2 => ?_)
      (step aG aC x y g c hp r0 hg1 hc1) hg2 hc2
    have := hr (i + 1) (by simpa using h1) (by simpa using h2)
    simp only [List.getElem_cons_succ, Array.size_push] at this ⊢
    rwa [Nat.add_assoc, Nat.add_comm 1 i]
  | [], _ :: _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _, _, _, _ => by simp at hl

/-- Two blocks of rows agree entry by entry, the check's entries through `F`. -/
def BlockAgree {β : Type} (d : Dictionary) (lay : Layout) (F : β → Term (TableAmbient.sig d))
    (aG : Array (D lay.syms)) (aC : Array β) : Prop :=
  aG.size = aC.size ∧ ∀ i (h1 : i < aG.size) (h2 : i < aC.size), RowAgree d lay aG[i] (F aC[i])

private theorem blockAgree_push {β : Type} {F : β → Term (TableAmbient.sig d)} {aG : Array (D lay.syms)}
    {aC : Array β} {g : D lay.syms} {c : β} (h : BlockAgree d lay F aG aC) (hr : RowAgree d lay g (F c)) :
    BlockAgree d lay F (aG.push g) (aC.push c) := by
  refine ⟨by simp [h.1], fun i h1 h2 => ?_⟩
  simp only [Array.size_push] at h1 h2
  rw [Array.getElem_push, Array.getElem_push]
  split
  · next hi => rw [dite_eq_left (h.1 ▸ hi)]; exact h.2 i hi _
  · next hi => rw [dite_eq_right (h.1 ▸ hi)]; exact hr

private theorem blockAgree_get {β : Type} {F : β → Term (TableAmbient.sig d)} {aG : Array (D lay.syms)}
    {aC : Array β} (h : BlockAgree d lay F aG aC) {i : Nat} {g : D lay.syms} (hg : aG[i]? = some g) :
    ∃ hi : i < aC.size, aG[i]'(h.1 ▸ hi) = g ∧ RowAgree d lay g (F aC[i]) := by
  have hi : i < aG.size := by
    rcases Nat.lt_or_ge i aG.size with l | l
    · exact l
    · rw [Array.getElem?_eq_none l] at hg; cases hg
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hg
  subst hg
  exact ⟨h.1 ▸ hi, rfl, h.2 i hi _⟩

private theorem moved_id (l : List UInt64) : moved id l = l := by
  unfold moved
  split
  · split <;> simp
  · rfl

/-- The table rows as both decoders read them. -/
theorem table_agree (ag : Agree d lay) {ds : Array UInt64} {ns : Array (Array UInt64)} {tn : Array (D lay.syms)}
    {ts : Array (Term d.sig)} (hG : decodeRows lay ns = some tn) (hC : TotalUnifyWire.graph ds ns = some ⟨d, ts⟩) :
    BlockAgree d lay TableAmbient.liftTerm tn ts := by
  unfold TotalUnifyWire.graph at hC
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hC
  obtain ⟨decls, _, ts', hts, heq⟩ := hC
  cases heq
  unfold decodeRows at hG
  rw [← Array.foldlM_toList] at hG hts
  refine fold2 (decodeRow lay) (TotalUnifyWire.node _) (BlockAgree _ lay TableAmbient.liftTerm)
    (fun _ x y => x = y) ?_ ns.toList ns.toList #[] #[] tn _ rfl (fun _ _ _ => rfl)
    ⟨rfl, fun i h => by simp at h⟩ hG hts
  intro aG aC x y g c hp hxy hg hc
  subst hxy
  refine blockAgree_push hp (row_agree ag (pl := id) (moved_id _).symm hg (node_lift hc) ?_)
  intro r g' u' hg' hu'
  obtain ⟨hi, rfl, hr⟩ := blockAgree_get hp hg'
  simp only [id, SessionWire.fetch, hi, ↓reduceDIte, Option.some.injEq] at hu'
  subst hu'
  exact hr

private theorem moveRows_row (off k : Nat) (row : Array UInt64) :
    (match row.toList with
      | kind :: id :: children =>
        if kind ≤ 1 then row else (kind :: id :: children.map (Theory.place off k)).toArray
      | _ => row).toList = moved (Theory.place off k) row.toList := by
  split
  · next kind id children heq =>
    unfold moved
    by_cases hk : kind ≤ 1 <;> simp [hk, heq]
  · next h =>
    unfold moved
    split
    · next kind id cs heq => exact absurd heq (h kind id cs)
    · rfl

private theorem moveRows_get (off : Nat) (rows : Array (Array UInt64)) (i : Nat) (h1 : i < rows.size)
    (h2 : i < (Theory.moveRows off rows).size) :
    (Theory.moveRows off rows)[i].toList = moved (Theory.place off i) rows[i].toList := by
  simp only [Theory.moveRows, Array.getElem_mapIdx]
  exact moveRows_row off i rows[i]

/-- The further rows as both decoders read them, below `2^64` rows in all. -/
theorem extra_agree (ag : Agree d lay) {base : Array (Term d.sig)} {extra : Array (Array UInt64)}
    {ex : Array (D lay.syms)} {more : Array (Term (TableAmbient.sig d))} (small : base.size + extra.size < UInt64.size)
    (hG : decodeRows lay extra = some ex)
    (hC : SessionWire.extend base (Theory.moveRows base.size extra) = some more) :
    BlockAgree d lay id ex more := by
  unfold decodeRows at hG
  unfold SessionWire.extend at hC
  rw [← Array.foldlM_toList] at hG hC
  have msize : (Theory.moveRows base.size extra).size = extra.size := by simp [Theory.moveRows]
  refine fold2 (decodeRow lay) (SessionWire.node base) (BlockAgree d lay id)
    (fun k x y => k < extra.size ∧ y.toList = moved (Theory.place base.size k) x.toList) ?_ extra.toList
    (Theory.moveRows base.size extra).toList #[] #[] ex more (by simp [msize]) (fun i h1 h2 => ?_)
    ⟨rfl, fun i h => by simp at h⟩ hG hC
  · intro aG aC x y g c hp ⟨hk, hxy⟩ hg hc
    refine blockAgree_push hp (row_agree ag hxy hg hc ?_)
    intro r g' u' hg' hu'
    obtain ⟨hi, rfl, hr⟩ := blockAgree_get hp hg'
    have hpl : (Theory.place base.size aG.size r).toNat = base.size + r.toNat := by
      unfold Theory.place
      rw [Nat.min_eq_left (by rw [hp.1]; exact Nat.le_of_lt hi)]
      exact UInt64.toNat_ofNat_of_lt' (by rw [hp.1] at hk; omega)
    rw [hpl] at hu'
    simp only [SessionWire.fetch, show ¬ base.size + r.toNat < base.size by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, Array.getElem?_eq_getElem hi, Option.some.injEq] at hu'
    subst hu'
    exact hr
  · simp only [Array.length_toList, Array.getElem_toList] at h1 h2 ⊢
    have := moveRows_get base.size extra i h1 h2
    simp only [List.size_toArray, List.length_nil, Nat.zero_add]
    exact ⟨h1, this⟩

private theorem decodeRows_size {rows : Array (Array UInt64)} {ex : Array (D lay.syms)}
    (h : decodeRows lay rows = some ex) : ex.size = rows.size := by
  unfold decodeRows at h
  rw [← Array.foldlM_toList] at h
  suffices ∀ (l : List (Array UInt64)) (acc out : Array (D lay.syms)),
      l.foldlM (fun done row => (decodeRow lay done row).map done.push) acc = some out →
        out.size = acc.size + l.length by
    simpa using this _ _ _ h
  intro l
  induction l with
  | nil => intro acc out h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | cons x xs ih =>
    intro acc out h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨g, _, rfl⟩, h⟩ := h
    rw [ih _ _ h]
    simp only [Array.size_push, List.length_cons]
    omega

end Rows

/-! ### What the check decodes -/

section Check
variable {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}

/-- The parts of a decoding of the check. -/
theorem checkAt_parts {extra : Array (Array UInt64)} {roots : Array UInt64} {fam : Array (Array UInt64)}
    {d : Dictionary} {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))}
    {ms : List (Substitution (TableAmbient.sig d))} (h : checkAt sig nodes rules extra roots fam = some ⟨d, rs, q, ms⟩) :
    ∃ (ts : Array (Term d.sig)) (more : Array (Term (TableAmbient.sig d))),
      TotalUnifyWire.graph (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ds
        (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns = some ⟨d, ts⟩ ∧
      ts.size = (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size ∧
      TotalUnifyWire.equations ts (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).es.toList = some rs ∧
      SessionWire.extend ts (Theory.moveRows ts.size extra) = some more ∧
      (roots.map (Theory.place ts.size extra.size)).toList.mapM (fun id => SessionWire.fetch ts more id.toNat) =
        some q := by
  unfold checkAt SessionVariantCheckWire.input at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨d0, ts⟩, hg, rules0, hr, more, he, terms, ho, mem, _, heq⟩ := h
  simp only [Sigma.mk.injEq] at heq
  obtain ⟨rfl, heq⟩ := heq
  simp only [heq_eq_eq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have size := SessionVariantCheckWire.graph_size hg
  refine ⟨ts, more, hg, size, hr, ?_, ?_⟩
  · rw [size]; exact he
  · rw [size]; exact ho

private theorem idLimit_eq : idLimit = 2 ^ 40 := rfl

private theorem fetch_place {d : Dictionary} {ts : Array (Term d.sig)} {more : Array (Term (TableAmbient.sig d))}
    {n : Nat} {r : UInt64} (hr : r.toNat < n) (small : ts.size + n < UInt64.size) :
    SessionWire.fetch ts more (Theory.place ts.size n r).toNat = more[r.toNat]? := by
  have hpl : (Theory.place ts.size n r).toNat = ts.size + r.toNat := by
    unfold Theory.place
    rw [Nat.min_eq_left (Nat.le_of_lt hr)]
    exact UInt64.toNat_ofNat_of_lt' (by omega)
  rw [hpl]
  simp only [SessionWire.fetch, show ¬ ts.size + r.toNat < ts.size by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- The roots of the query as both decoders read them: as many arguments as
observations, each argument at the raw variables the image of its observation
modulo AC and C, and each argument clean and well formed over slots with a sort
code and an identifier below `2^40`. -/
theorem query_agree {extra : Array (Array UInt64)} {roots : Array UInt64} {fam : Array (Array UInt64)}
    {ex : Array (D (layout sig).syms)} {args : List (D (layout sig).syms)} {d : Dictionary} {rs : Problem d.sig}
    {q : List (Term (TableAmbient.sig d))} {ms : List (Substitution (TableAmbient.sig d))}
    (small : (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns.size + extra.size < UInt64.size)
    (hex : decodeRows (layout sig) extra = some ex)
    (hargs : roots.toList.mapM (fun r => ex[r.toNat]?) = some args)
    (hin : checkAt sig nodes rules extra roots fam = some ⟨d, rs, q, ms⟩) (ag : Agree d (layout sig)) :
    args.length = q.length ∧
    (∀ i (h1 : i < q.length) (h2 : i < args.length),
      EquivB (embT d (layout sig) q[i]) (Dag.eval (fun s => .var (rawVarOf s)) args[i])) ∧
    ∀ a ∈ args, cleanD (layout sig) a = true ∧ a.Wf ∧ ∀ s ∈ a.vars, s % 8 ≤ 4 ∧ s / 8 < 2 ^ 40 := by
  obtain ⟨ts, more, _, size, _, he, ho⟩ := checkAt_parts hin
  rw [← size] at small
  have hb := extra_agree ag small hex he
  have exs := decodeRows_size hex
  rw [Array.toList_map] at ho
  have both := mapM_both (d := d) (lay := layout sig) (done := ex) (pl := Theory.place ts.size extra.size)
    (look := fun id => SessionWire.fetch ts more id.toNat) (fun r g u hg hu => by
      obtain ⟨hi, rfl, hr⟩ := blockAgree_get hb hg
      have hr' : r.toNat < extra.size := by rw [← exs, hb.1]; exact hi
      simp only [fetch_place hr' small, Array.getElem?_eq_getElem hi, Option.some.injEq] at hu
      subst hu
      exact hr) roots.toList args q hargs ho
  refine ⟨both.length, fun i h1 h2 => ?_, fun a ha => ?_⟩
  · rw [(both.get i h2 h1).1]
    exact .refl _
  · rw [← idLimit_eq]
    exact both_facts both a ha

end Check

/-! ### Numbering the slots of a pair -/

section Numbering
variable {y : Syms}

private theorem mem_foldl_dfsVars' (args : List (D y))
    (ih : ∀ d ∈ args, ∀ acc x, x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars) :
    ∀ acc x, x ∈ args.foldl dfsVars acc ↔ x ∈ acc ∨ x ∈ args.flatMap Dag.vars := by
  induction args with
  | nil => simp
  | cons d ds ihs =>
    intro acc x
    rw [List.foldl_cons, ihs (fun d' hd' => ih d' (List.mem_cons_of_mem _ hd')), ih d List.mem_cons_self]
    simp [or_assoc]

private theorem mem_dfsVars' (d : D y) : ∀ (acc : Array Nat) (x : Nat), x ∈ dfsVars acc d ↔ x ∈ acc ∨ x ∈ d.vars := by
  induction d using Dag.induct' with
  | var i =>
    intro acc x
    simp only [dfsVars, Dag.vars, List.mem_singleton]
    split
    · next h =>
      have := Array.contains_iff_mem.mp h
      constructor
      · exact Or.inl
      · rintro (h' | rfl)
        · exact h'
        · exact this
    · simp [Array.mem_push]
  | atom a => simp [dfsVars, Dag.vars]
  | free f args ih =>
    intro acc x
    simp only [dfsVars, List.foldl_attach, Dag.vars_free]
    exact mem_foldl_dfsVars' args ih acc x
  | comm f a b ia ib =>
    intro acc x
    simp only [dfsVars, Dag.vars, List.mem_append]
    rw [ib, ia, or_assoc]
  | ac f args ih =>
    intro acc x
    simp only [dfsVars, List.foldl_attach, Dag.vars_ac]
    exact mem_foldl_dfsVars' args ih acc x

private theorem hashFold_keep' (k : Nat) : ∀ (L : List (Nat × Nat)) (m : Std.HashMap Nat Nat),
    k ∉ L.map Prod.fst → (L.foldl (fun m (x : Nat × Nat) => m.insert x.1 x.2) m).getD k 0 = m.getD k 0
  | [], _, _ => rfl
  | (v, j) :: L, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, hashFold_keep' k L _ h.2, Std.HashMap.getD_insert]
    have : (v == k) = false := by simpa using Ne.symm h.1
    simp [this]

private theorem hashFold_mem' : ∀ (L : List (Nat × Nat)) (m : Std.HashMap Nat Nat) (k : Nat),
    k ∈ L.map Prod.fst → (k, (L.foldl (fun m (x : Nat × Nat) => m.insert x.1 x.2) m).getD k 0) ∈ L
  | [], _, _, h => by simp at h
  | (v, j) :: L, m, k, h => by
    rw [List.foldl_cons]
    by_cases hk : k ∈ L.map Prod.fst
    · exact List.mem_cons_of_mem _ (hashFold_mem' L _ k hk)
    · have hv : k = v ∨ k ∈ L.map Prod.fst := by simpa using h
      have hv : k = v := hv.resolve_right hk
      subst hv
      rw [hashFold_keep' k L _ hk]
      simp

private theorem setFold_keep' (k : Nat) : ∀ (L : List (Nat × Nat)) (a : Array Nat),
    k ∉ L.map Prod.fst → (L.foldl (fun a (x : Nat × Nat) => a.setIfInBounds x.1 x.2) a).getD k 0 = a.getD k 0
  | [], _, _ => rfl
  | (v, j) :: L, a, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, setFold_keep' k L _ h.2]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Ne.symm h.1, ite_false]

private theorem setFold_mem' : ∀ (L : List (Nat × Nat)) (a : Array Nat) (k : Nat), k < a.size →
    k ∈ L.map Prod.fst → (k, (L.foldl (fun a (x : Nat × Nat) => a.setIfInBounds x.1 x.2) a).getD k 0) ∈ L
  | [], _, _, _, h => by simp at h
  | (v, j) :: L, a, k, ha, h => by
    rw [List.foldl_cons]
    by_cases hk : k ∈ L.map Prod.fst
    · exact List.mem_cons_of_mem _ (setFold_mem' L _ k (by simpa using ha) hk)
    · have hv : k = v ∨ k ∈ L.map Prod.fst := by simpa using h
      have hv : k = v := hv.resolve_right hk
      subst hv
      rw [setFold_keep' k L _ hk]
      simp [Array.getD_eq_getD_getElem?, ha]

/-- Where `slotOf` of an order sends an index that the order lists. -/
private theorem slotOf_spec (order : Array Nat) (n k : Nat) (hk : k < n) (mem : k ∈ order) :
    ∃ h : (order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate n 0)).getD k 0 < order.size,
      order[(order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate n 0)).getD k 0] = k := by
  have hin : k ∈ order.zipIdx.toList.map Prod.fst := by
    obtain ⟨p, hp, e⟩ := Array.mem_iff_getElem.mp mem
    exact List.mem_map.mpr ⟨(k, p), by
      rw [Array.toList_zipIdx]; exact List.mem_zipIdx_iff_getElem?.mpr (by simp; rw [Array.getElem?_eq_getElem hp, e]),
      rfl⟩
  have m := setFold_mem' order.zipIdx.toList (Array.replicate n 0) k (by simpa using hk) hin
  rw [Array.foldl_toList] at m
  obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (Array.mem_def.mpr m)
  exact ⟨lt, eq.symm⟩

/-- `mkEqn` renumbers the slots `0 … n-1` along an order that lists each of them. -/
theorem mkEqn_spec (rt : RankTable) (idx : Nat) (sorts : Array SortId) (names : Array Nat) (lhs rhs : D y) :
    ∃ jOf : Nat → Nat,
      (∀ μ, EquivB (Dag.eval μ (mkEqn rt idx sorts names lhs rhs).lhs) (Dag.eval (fun k => μ (jOf k)) lhs)) ∧
      (∀ μ, EquivB (Dag.eval μ (mkEqn rt idx sorts names lhs rhs).rhs) (Dag.eval (fun k => μ (jOf k)) rhs)) ∧
      ∀ k < sorts.size, (mkEqn rt idx sorts names lhs rhs).sorts.getD (jOf k) .msg = sorts.getD k .msg ∧
        (mkEqn rt idx sorts names lhs rhs).names.getD (jOf k) 0 = names.getD k 0 := by
  have key : ∃ order : Array Nat, (∀ k < sorts.size, k ∈ order) ∧
      (mkEqn rt idx sorts names lhs rhs).sorts = order.map (fun v => sorts.getD v .msg) ∧
      (mkEqn rt idx sorts names lhs rhs).names = order.map (fun v => names.getD v 0) ∧
      (∃ r1 so1, (mkEqn rt idx sorts names lhs rhs).lhs = norm r1 so1 (rename (fun k =>
        (order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate sorts.size 0)).getD k 0) lhs)) ∧
      (∃ r1 so1, (mkEqn rt idx sorts names lhs rhs).rhs = norm r1 so1 (rename (fun k =>
        (order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate sorts.size 0)).getD k 0) rhs)) := by
    refine ⟨_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    intro k hk
    simp only [Array.mem_append, Array.mem_filter, Array.mem_range]
    refine (Classical.em _).elim Or.inl (fun h => Or.inr ⟨hk, ?_⟩)
    simpa [Array.contains_iff_mem] using h
  obtain ⟨order, hall, hs, hn, ⟨r1, so1, hl⟩, ⟨r2, so2, hr⟩⟩ := key
  refine ⟨fun k => (order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate sorts.size 0)).getD k 0,
    fun μ => ?_, fun μ => ?_, fun k hk => ?_⟩
  · rw [hl]
    exact (eval_norm _ _ _ _).trans (by rw [eval_rename]; exact .refl _)
  · rw [hr]
    exact (eval_norm _ _ _ _).trans (by rw [eval_rename]; exact .refl _)
  · obtain ⟨lt, e⟩ := slotOf_spec order sorts.size k hk (hall k hk)
    dsimp only
    generalize (order.zipIdx.foldl (fun a (v, j) => a.setIfInBounds v j) (Array.replicate sorts.size 0)).getD k 0 = j
      at lt e ⊢
    rw [hs, hn]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem lt, Option.map_some,
      Option.getD_some, e]
    exact ⟨trivial, trivial⟩

/-- `numbered` on a pair: a renaming of the slots into the raw slots it lists. -/
theorem numbered_pair (lay : Layout) (l r : D lay.syms) :
    ∃ (sl : Nat → Nat) (vs : Array Nat),
      numbered lay [l, r] = ([rename sl l, rename sl r], vs.map (fun v => (sortOfCode (v % 8)).getD .msg),
        vs.map (· / 8)) ∧
      ∀ s, s ∈ l.vars ∨ s ∈ r.vars → ∃ h : sl s < vs.size, vs[sl s] = s := by
  refine ⟨_, _, rfl, fun s hs => ?_⟩
  simp only [List.foldl_cons, List.foldl_nil]
  have hv : s ∈ dfsVars (dfsVars #[] l) r := by
    rw [mem_dfsVars', mem_dfsVars']
    rcases hs with hs | hs
    · exact .inl (.inr hs)
    · exact .inr hs
  obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.mp hv
  have hin : (dfsVars (dfsVars #[] l) r)[p] ∈ (dfsVars (dfsVars #[] l) r).zipIdx.toList.map Prod.fst :=
    List.mem_map.mpr ⟨((dfsVars (dfsVars #[] l) r)[p], p), by
      rw [Array.toList_zipIdx]; exact List.mem_zipIdx_iff_getElem?.mpr (by simp), rfl⟩
  have mem := hashFold_mem' (dfsVars (dfsVars #[] l) r).zipIdx.toList {} _ hin
  rw [Array.foldl_toList] at mem
  obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (Array.mem_def.mpr mem)
  exact ⟨lt, eq.symm⟩

/-- The equation `answer` builds from a pair of dags (`ruleTuplesOf`). -/
def pairEqn (rt : RankTable) (lay : Layout) (l r : D lay.syms) : Eqn lay.syms :=
  match numbered lay [l, r] with
  | ([l', r'], sorts, names) => mkEqn rt 0 sorts names l' r'
  | _ => mkEqn rt 0 #[] #[] l r

/-- The sides of `pairEqn` are the sides of the pair over renamed slots; the
slot of a raw slot `s` has the sort of code `s % 8` and the name `s / 8`. -/
theorem pairEqn_spec (rt : RankTable) (lay : Layout) (l r : D lay.syms) :
    ∃ jOf : Nat → Nat,
      (∀ μ, EquivB (Dag.eval μ (pairEqn rt lay l r).lhs) (Dag.eval (fun s => μ (jOf s)) l)) ∧
      (∀ μ, EquivB (Dag.eval μ (pairEqn rt lay l r).rhs) (Dag.eval (fun s => μ (jOf s)) r)) ∧
      ∀ s, s ∈ l.vars ∨ s ∈ r.vars → (pairEqn rt lay l r).sorts.getD (jOf s) .msg = (sortOfCode (s % 8)).getD .msg ∧
        (pairEqn rt lay l r).names.getD (jOf s) 0 = s / 8 := by
  obtain ⟨sl, vs, hnum, hvs⟩ := numbered_pair lay l r
  unfold pairEqn
  rw [hnum]
  dsimp only
  obtain ⟨jOf, h1, h2, h3⟩ := mkEqn_spec rt 0 (vs.map fun v => (sortOfCode (v % 8)).getD .msg) (vs.map (· / 8))
    (rename sl l) (rename sl r)
  refine ⟨fun s => jOf (sl s), fun μ => (h1 μ).trans (by rw [eval_rename]; exact .refl _),
    fun μ => (h2 μ).trans (by rw [eval_rename]; exact .refl _), fun s hs => ?_⟩
  obtain ⟨lt, e⟩ := hvs s hs
  obtain ⟨e1, e2⟩ := h3 (sl s) (by simpa using lt)
  rw [e1, e2]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem lt, Option.map_some,
    Option.getD_some, e]
  exact ⟨trivial, trivial⟩

private theorem mem_normShallow' (r : Ranks (Sig y)) (so : Nat → Option SortId) (d : D y) :
    ∀ x, x ∈ (normShallow r so d).vars ↔ x ∈ d.vars := by
  induction d using Dag.induct' with
  | var i => simp [normShallow]
  | atom a => simp [normShallow]
  | free f args ih =>
    intro x
    simp only [normShallow, Dag.vars_free, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d, hd, (ih d hd x).mp hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, (ih d hd x).mpr hx⟩
  | comm f a b ia ib =>
    intro x
    simp only [normShallow, Dag.mkComm]
    split
    · simp only [Dag.vars, List.mem_append, ia, ib]; exact or_comm
    · simp only [Dag.vars, List.mem_append, ia, ib]
  | ac f args ih =>
    intro x
    simp only [normShallow, Dag.vars_ac, List.mem_flatMap, List.attach_map_val]
    constructor
    · rintro ⟨d', hd', hx⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hd')
      exact ⟨d, hd, (ih d hd x).mp hx⟩
    · rintro ⟨d, hd, hx⟩
      exact ⟨_, (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map_of_mem hd), (ih d hd x).mpr hx⟩

private theorem flatMap_congr'' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr'' fun z hz => h z (List.mem_cons_of_mem _ hz)]

private theorem vars_rename' (θ : Nat → Nat) (d : D y) : (rename θ d).vars = d.vars.map θ := by
  induction d using Dag.induct' with
  | var i => simp [rename, Dag.vars]
  | atom a => simp [rename, Dag.vars]
  | free f args ih =>
    simp only [rename, Dag.vars_free, List.map_flatMap, List.attach_map_val, List.flatMap_map]
    exact flatMap_congr'' fun d hd => ih d hd
  | comm f a b ia ib => simp [rename, Dag.vars, ia, ib]
  | ac f args ih =>
    simp only [rename, Dag.vars_ac, List.map_flatMap, List.attach_map_val, List.flatMap_map]
    exact flatMap_congr'' fun d hd => ih d hd

private theorem foldl_dfsVars_nodup (args : List (D y))
    (ih : ∀ d ∈ args, ∀ acc : Array Nat, acc.toList.Nodup → (dfsVars acc d).toList.Nodup) :
    ∀ acc : Array Nat, acc.toList.Nodup → (args.foldl dfsVars acc).toList.Nodup := by
  induction args with
  | nil => intro acc h; exact h
  | cons d ds ihs =>
    intro acc h
    rw [List.foldl_cons]
    exact ihs (fun d' hd' => ih d' (List.mem_cons_of_mem _ hd')) _ (ih d List.mem_cons_self acc h)

/-- `dfsVars` lists each slot once. -/
theorem dfsVars_nodup (d : D y) : ∀ acc : Array Nat, acc.toList.Nodup → (dfsVars acc d).toList.Nodup := by
  induction d using Dag.induct' with
  | var i =>
    intro acc h
    simp only [dfsVars]
    split
    · exact h
    · next hc =>
      have hi : i ∉ acc.toList := fun m => hc (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp m))
      rw [Array.toList_push, List.nodup_append]
      exact ⟨h, by simp, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun e => hi (e ▸ ha)⟩
  | atom a => intro acc h; simp only [dfsVars]; exact h
  | free f args ih =>
    intro acc h
    simp only [dfsVars, List.foldl_attach]
    exact foldl_dfsVars_nodup args ih acc h
  | comm f a b ia ib =>
    intro acc h
    simp only [dfsVars]
    exact ib _ (ia acc h)
  | ac f args ih =>
    intro acc h
    simp only [dfsVars, List.foldl_attach]
    exact foldl_dfsVars_nodup args ih acc h

/-- `numbered` on one root: a renaming of the slots into the raw slots it lists. -/
theorem numbered_one (lay : Layout) (g : D lay.syms) :
    ∃ (sl : Nat → Nat) (vs : Array Nat),
      numbered lay [g] = ([rename sl g], vs.map (fun v => (sortOfCode (v % 8)).getD .msg), vs.map (· / 8)) ∧
      ∀ s ∈ g.vars, ∃ h : sl s < vs.size, vs[sl s] = s := by
  refine ⟨_, _, rfl, fun s hs => ?_⟩
  simp only [List.foldl_cons, List.foldl_nil]
  have hv : s ∈ dfsVars #[] g := (mem_dfsVars' g #[] s).mpr (.inr hs)
  obtain ⟨p, hp, rfl⟩ := Array.mem_iff_getElem.mp hv
  have hin : (dfsVars #[] g)[p] ∈ (dfsVars #[] g).zipIdx.toList.map Prod.fst :=
    List.mem_map.mpr ⟨((dfsVars #[] g)[p], p), by
      rw [Array.toList_zipIdx]; exact List.mem_zipIdx_iff_getElem?.mpr (by simp), rfl⟩
  have mem := hashFold_mem' (dfsVars #[] g).zipIdx.toList {} _ hin
  rw [Array.foldl_toList] at mem
  obtain ⟨lt, eq⟩ := Array.mem_zipIdx' (Array.mem_def.mpr mem)
  exact ⟨lt, eq.symm⟩

end Numbering

/-! ### The rules of the table and the equations of the module -/

section Rules
variable {d : Dictionary} {lay : Layout}

private theorem occurs_fold {s : Signature} (f : s.ACSym) {v : Variable} :
    ∀ (t : Term s) (ts : List (Term s)),
      (ACRepresentation.fold f t ts).Occurs v → t.Occurs v ∨ ∃ u ∈ ts, u.Occurs v
  | t, [], h => .inl h
  | t, u :: us, h => by
    rcases h with h | h
    · exact .inl h
    · rcases occurs_fold f u us h with h | ⟨w, hw, h⟩
      · exact .inr ⟨u, List.mem_cons_self, h⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ hw, h⟩

/-- A variable of the value of a well-formed dag is a variable of the value of one of its slots. -/
theorem occurs_of_eval {s : Signature} {ρ : Nat → Term s} {v : Variable} (g : Dag s) (hg : g.Wf)
    (h : (Dag.eval ρ g).Occurs v) : ∃ i ∈ g.vars, (ρ i).Occurs v := by
  induction g using Dag.induct' with
  | var i => exact ⟨i, by simp [Dag.vars], by simpa [Dag.eval_var] using h⟩
  | atom a => rw [Dag.eval_atom] at h; exact h.elim
  | free f args ih =>
    unfold Dag.Wf at hg
    rw [Dag.eval_free] at h
    obtain ⟨i, hi⟩ := h
    have lt : i.val < args.length := by rw [hg.1]; exact i.isLt
    dsimp only at hi
    rw [Dag.getD_map_eval ρ args i lt] at hi
    obtain ⟨j, hj, hj'⟩ := ih _ (List.getElem_mem lt) (hg.2 _ (List.getElem_mem lt)) hi
    exact ⟨j, by rw [Dag.vars_free]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, hj⟩, hj'⟩
  | comm f a b ia ib =>
    unfold Dag.Wf at hg
    rw [Dag.eval_comm] at h
    rcases h with h | h
    · obtain ⟨j, hj, hj'⟩ := ia hg.1 h
      exact ⟨j, by simp [Dag.vars, hj], hj'⟩
    · obtain ⟨j, hj, hj'⟩ := ib hg.2 h
      exact ⟨j, by simp [Dag.vars, hj], hj'⟩
  | ac f args ih =>
    unfold Dag.Wf at hg
    rw [Dag.eval_ac] at h
    have pick : ∀ u ∈ args.map (Dag.eval ρ), u.Occurs v → ∃ i ∈ (Dag.ac f args).vars, (ρ i).Occurs v := by
      intro u hu ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, hj, hj'⟩ := ih x hx (hg.2 x hx) ho
      exact ⟨j, by rw [Dag.vars_ac]; exact List.mem_flatMap.mpr ⟨x, hx, hj⟩, hj'⟩
    cases hm : args.map (Dag.eval ρ) with
    | nil =>
      have : args.length = 0 := by simpa using congrArg List.length hm
      have := hg.1
      omega
    | cons t ts =>
      rw [hm] at h
      rcases occurs_fold f t ts h with h | ⟨u, hu, h⟩
      · exact pick t (by rw [hm]; exact List.mem_cons_self) h
      · exact pick u (by rw [hm]; exact List.mem_cons_of_mem _ hu) h

private theorem both_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Both R xs ys) :
    ∀ b ∈ ys, ∃ a ∈ xs, R a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, r⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

private theorem both_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : Both R xs ys) :
    ∀ a ∈ xs, ∃ b ∈ ys, R a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, r⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

/-- The rule pairs of the generator and of the check, entry by entry. -/
theorem pairs_both {tn : Array (D lay.syms)} {ts : Array (Term d.sig)}
    (hb : BlockAgree d lay TableAmbient.liftTerm tn ts) :
    ∀ (es : List UInt64) (tr : List (D lay.syms × D lay.syms)) (rs : Problem d.sig),
      sidePairs tn es = some tr → TotalUnifyWire.equations ts es = some rs →
      Both (fun (p : D lay.syms × D lay.syms) (e : Equation d.sig) =>
        RowAgree d lay p.1 (TableAmbient.liftTerm e.lhs) ∧ RowAgree d lay p.2 (TableAmbient.liftTerm e.rhs)) tr rs
  | [], tr, rs, h1, h2 => by
    simp only [sidePairs, TotalUnifyWire.equations, Option.some.injEq] at h1 h2
    subst h1; subst h2; exact .nil
  | [_], _, _, h1, _ => by simp [sidePairs] at h1
  | i :: j :: rest, tr, rs, h1, h2 => by
    simp only [sidePairs, TotalUnifyWire.equations, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h1 h2
    obtain ⟨a, ha, b, hb', tr', htr, rfl⟩ := h1
    obtain ⟨x, hx, z, hz, rs', hrs, rfl⟩ := h2
    obtain ⟨hi, rfl, ra⟩ := blockAgree_get hb ha
    obtain ⟨hj, rfl, rb⟩ := blockAgree_get hb hb'
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hx
    rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hz
    subst hx; subst hz
    exact .cons ⟨ra, rb⟩ (pairs_both hb rest tr' rs' htr hrs)

/-- An instance of a rule of the table, through `embT`, is the value of the rule's dag. -/
theorem side_forward (ag : Agree d lay) {l : D lay.syms} {u : Term (TableAmbient.sig d)} (hra : RowAgree d lay l u)
    (σ : Substitution (TableAmbient.sig d)) {ρ : Nat → Term (Sig lay.syms)}
    (hρ : ∀ s ∈ l.vars, ρ s = embT d lay (σ.image (rawVarOf s))) :
    Dag.eval ρ l = embT d lay (σ.apply u) := by
  rw [Dag.eval_congr (ρ' := fun s => (Term.var (rawVarOf s)).subst fun v => embT d lay (σ.image v)) l hρ,
    ← Dag.eval_subst _ _ _ hra.2.2.1, hra.1, ← embT_subst ag]
  rfl

/-- The value of a rule's dag read back is an instance of the rule of the table. -/
theorem side_backward (ag : Agree d lay) {l : D lay.syms} {u : Term (TableAmbient.sig d)} (hra : RowAgree d lay l u)
    (μ : Nat → Term (Sig lay.syms)) (θ : Substitution (TableAmbient.sig d))
    (hθ : ∀ s ∈ l.vars, θ.image (rawVarOf s) = backT d lay (μ s)) :
    EquivB (backT d lay (Dag.eval μ l)) (θ.apply u) := by
  let τ : Variable → Term (Sig lay.syms) := fun v => μ (8 * v.id + codeOfSort v.sort)
  have hτ : ∀ s ∈ l.vars, μ s = (Term.var (rawVarOf s)).subst τ := by
    intro s hs
    have h4 := (hra.2.2.2 s hs).1
    simp only [Term.subst, τ, rawVarOf, codeOfSort_sortOfCode h4]
    rw [Nat.div_add_mod]
  rw [Dag.eval_congr l hτ, ← Dag.eval_subst _ _ _ hra.2.2.1, hra.1, backT_subst, backT_embT ag]
  refine Term.subst_equiv _ _ u fun v hv => ?_
  have occ : (Dag.eval (fun s => .var (rawVarOf s)) l).Occurs v := by
    rw [hra.1]; exact (embT_occurs ag u v).mpr hv
  obtain ⟨s, hs, hv'⟩ := occurs_of_eval l hra.2.2.1 occ
  have e : v = rawVarOf s := hv'
  subst e
  rw [hθ s hs]
  simp only [τ, rawVarOf, codeOfSort_sortOfCode (hra.2.2.2 s hs).1, Nat.div_add_mod]
  exact .refl _

private theorem ruleTuplesOf_eq (sig : Theory.Signature) (w : Array (Array UInt64))
    (rules : List (D (layout sig).syms × D (layout sig).syms)) :
    ruleTuplesOf sig w rules = rules.map fun p =>
      Tuple.make #[(pairEqn (rankTable (layout sig) w) (layout sig) p.1 p.2).lhs,
        (pairEqn (rankTable (layout sig) w) (layout sig) p.1 p.2).rhs]
        (pairEqn (rankTable (layout sig) w) (layout sig) p.1 p.2).sorts := by
  unfold ruleTuplesOf
  congr 1

private theorem mem_liftRules {rs : Problem d.sig} {r : Equation (TableAmbient.sig d)}
    (h : r ∈ TableAmbient.liftRules rs) :
    ∃ e ∈ rs, r = ⟨TableAmbient.liftTerm e.lhs, TableAmbient.liftTerm e.rhs⟩ := by
  unfold TableAmbient.liftRules SignatureExtension.query at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact ⟨e, he, rfl⟩

private theorem lift_mem_liftRules {rs : Problem d.sig} {e : Equation d.sig} (h : e ∈ rs) :
    (⟨TableAmbient.liftTerm e.lhs, TableAmbient.liftTerm e.rhs⟩ : Equation (TableAmbient.sig d)) ∈
      TableAmbient.liftRules rs := by
  unfold TableAmbient.liftRules SignatureExtension.query
  exact List.mem_map.mpr ⟨e, h, rfl⟩

end Rules

section RulesMatch
variable [Interrupt] {sig : Theory.Signature} {nodes : Array (Array UInt64)} {rules : Array UInt64}

/-- The equations of the module are the rules of the table: `sameRules`, on
the rules of the table as both decoders read them. -/
theorem rules_match {w : Array (Array UInt64)} {eqs : List (D (layout sig).syms × D (layout sig).syms)}
    {tn : Array (D (layout sig).syms)} {tableRules : List (D (layout sig).syms × D (layout sig).syms)}
    {extra : Array (Array UInt64)} {roots : Array UInt64} {fam : Array (Array UInt64)} {d : Dictionary}
    {rs : Problem d.sig} {q : List (Term (TableAmbient.sig d))} {ms : List (Substitution (TableAmbient.sig d))}
    (htn : decodeRows (layout sig) (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).ns = some tn)
    (hrules : sidePairs tn (Theory.wirePacket sig.flags sig.free sig.ac nodes rules).es.toList = some tableRules)
    (hs : sortedB (layout sig).syms = true)
    (same : sameRules (theoryOf sig w eqs) (ruleTuplesOf sig w tableRules) = true)
    (hin : checkAt sig nodes rules extra roots fam = some ⟨d, rs, q, ms⟩) (ag : Agree d (layout sig)) :
    RulesMatch d (layout sig) rs (theoryOf sig w eqs) := by
  obtain ⟨ts, more, hg, _, hrs, _, _⟩ := checkAt_parts hin
  have pb := pairs_both (table_agree ag htn hg) _ _ _ hrules hrs
  have sorted := sortedB_sound hs
  unfold sameRules at same
  simp only [Bool.and_eq_true, Array.all_eq_true', List.all_eq_true, Array.any_eq_true', List.any_eq_true] at same
  obtain ⟨same1, same2⟩ := same
  rw [ruleTuplesOf_eq] at same1 same2
  refine ⟨fun r hr σ => ?_, fun e he κ hκ => ?_⟩
  · obtain ⟨ec, hec, rfl⟩ := mem_liftRules hr
    obtain ⟨⟨l, rr⟩, hp, ral, rar⟩ := both_left pb ec hec
    obtain ⟨e, he, hsub⟩ := same2 _ (List.mem_map_of_mem hp)
    have inst := Tuple.subsumesChecked_sound sorted hsub
    obtain ⟨jOf, hjl, hjr, hjs⟩ := pairEqn_spec (rankTable (layout sig) w) (layout sig) l rr
    let E0 := pairEqn (rankTable (layout sig) w) (layout sig) l rr
    let ρ : Nat → Term (Sig (layout sig).syms) := fun j =>
      embT d (layout sig) (σ.image ⟨E0.names.getD j 0, E0.sorts.getD j .msg⟩)
    obtain ⟨κ, hκ, heach⟩ := inst.2 ρ fun j => embT_sort ag (σ.sorted _)
    have hρ : ∀ s, s ∈ l.vars ∨ s ∈ rr.vars → ρ (jOf s) = embT d (layout sig) (σ.image (rawVarOf s)) := by
      intro s hs
      obtain ⟨e1, e2⟩ := hjs s hs
      simp only [ρ, E0, e1, e2, rawVarOf]
    refine ⟨e, he, κ, hκ, ?_, ?_⟩
    · have h0 := heach 0 (by simp [Tuple.make])
      refine h0.trans ((hjl ρ).trans ?_)
      rw [side_forward ag ral σ fun s hs => hρ s (.inl hs)]
      exact .refl _
    · have h1 := heach 1 (by simp [Tuple.make])
      refine h1.trans ((hjr ρ).trans ?_)
      rw [side_forward ag rar σ fun s hs => hρ s (.inr hs)]
      exact .refl _
  · classical
    obtain ⟨T, hT, hsub⟩ := same1 e he
    obtain ⟨⟨l, rr⟩, hp, rfl⟩ := List.mem_map.mp hT
    obtain ⟨ec, hec, ral, rar⟩ := both_right pb (l, rr) hp
    have inst := Tuple.subsumesChecked_sound sorted hsub
    obtain ⟨jOf, hjl, hjr, hjs⟩ := pairEqn_spec (rankTable (layout sig) w) (layout sig) l rr
    obtain ⟨μ, hμ, heach⟩ := inst.2 κ hκ
    let E0 := pairEqn (rankTable (layout sig) w) (layout sig) l rr
    let L : List Variable := (l.vars ++ rr.vars).map rawVarOf
    let img : Variable → Term (TableAmbient.sig d) := fun v =>
      if v ∈ L ∧ E0.sorts.getD (jOf (8 * v.id + codeOfSort v.sort)) .msg = v.sort then
        backT d (layout sig) (μ (jOf (8 * v.id + codeOfSort v.sort)))
      else .var v
    let θ : Substitution (TableAmbient.sig d) :=
      { image := img
        support := L
        outside := fun v hv => by simp only [img, hv, false_and, ↓reduceIte]
        sorted := fun v => by
          simp only [img]
          split
          · next h =>
            have hj : HasSort (μ (jOf (8 * v.id + codeOfSort v.sort)))
                (E0.sorts.getD (jOf (8 * v.id + codeOfSort v.sort)) .msg) := hμ _
            rw [h.2] at hj
            exact backT_sort ag hj
          · exact .var v }
    have hθ : ∀ s, (s ∈ l.vars ∨ s ∈ rr.vars) → s % 8 ≤ 4 →
        θ.image (rawVarOf s) = backT d (layout sig) (μ (jOf s)) := by
      intro s hs h4
      have code : 8 * (rawVarOf s).id + codeOfSort (rawVarOf s).sort = s := by
        simp only [rawVarOf, codeOfSort_sortOfCode h4]
        exact Nat.div_add_mod s 8
      have cond : rawVarOf s ∈ L ∧ E0.sorts.getD (jOf s) .msg = (rawVarOf s).sort := by
        refine ⟨List.mem_map_of_mem (List.mem_append.mpr hs), ?_⟩
        rw [(hjs s hs).1]
        rfl
      show img (rawVarOf s) = _
      simp only [img, code, cond, and_self, ↓reduceIte]
    refine ⟨_, lift_mem_liftRules hec, θ, ?_, ?_⟩
    · have h0 := heach 0 (by simp [Tuple.make])
      refine (backT_equiv h0.symm).trans ((backT_equiv (hjl μ)).trans ?_)
      exact side_backward ag ral (fun s => μ (jOf s)) θ fun s hs => hθ s (.inl hs) (ral.2.2.2 s hs).1
    · have h1 := heach 1 (by simp [Tuple.make])
      refine (backT_equiv h1.symm).trans ((backT_equiv (hjr μ)).trans ?_)
      exact side_backward ag rar (fun s => μ (jOf s)) θ fun s hs => hθ s (.inr hs) (rar.2.2.2 s hs).1

end RulesMatch

/-! ### The query variables of the root -/

section Order
variable {lay : Layout}

private theorem vars_wrapArgs {args : List (D lay.syms)} {s : Nat} (h : s ∈ (wrapArgs lay args).vars) :
    ∃ a ∈ args, s ∈ a.vars := by
  unfold wrapArgs at h
  rw [Dag.vars_free, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  induction args with
  | nil => simp [Dag.vars_free] at h
  | cons a as ih =>
    rw [List.foldr_cons, Dag.vars_free, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, h⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The query variables of the root's slots: distinct slots of the root are
distinct query variables, and each has a name below `2^64`. -/
theorem order_facts [Interrupt] {th : Theory lay.syms} {fuel layers : Nat} {args : List (D lay.syms)}
    {qd : D lay.syms} {qsorts : Array SortId} {qnames : Array Nat} {out : Array (Variant lay.syms)}
    {order : Array Nat} {st : SearchSt lay.syms}
    (hnum : numbered lay [wrapArgs lay args] = ([qd], qsorts, qnames))
    (hs : search th fuel layers qsorts qnames qd = some (out, order, st))
    (slots : ∀ a ∈ args, ∀ s ∈ a.vars, s % 8 ≤ 4 ∧ s / 8 < 2 ^ 40) :
    (∀ j k, j < order.size → k < order.size →
      (⟨qnames.getD (order.getD j 0) 0, qsorts.getD (order.getD j 0) .msg⟩ : Variable) =
        ⟨qnames.getD (order.getD k 0) 0, qsorts.getD (order.getD k 0) .msg⟩ → j = k) ∧
    ∀ j < order.size, qnames.getD (order.getD j 0) 0 < UInt64.size := by
  unfold search at hs
  obtain ⟨⟨r, order'⟩, hroot, h⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨out1, st1⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  unfold root at hroot
  obtain ⟨term, _, heq⟩ := Option.map_eq_some_iff.mp hroot
  simp only [Prod.mk.injEq] at heq
  obtain ⟨-, rfl⟩ := heq
  obtain ⟨sl, vs, hnum', hvs⟩ := numbered_one lay (wrapArgs lay args)
  rw [hnum'] at hnum
  simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hnum
  obtain ⟨rfl, rfl, rfl⟩ := hnum
  generalize hord : dfsVars #[] (normShallow (th.rt.ranks fun x => (vs.map (· / 8)).getD x 0)
    (fun i => (vs.map fun v => (sortOfCode (v % 8)).getD .msg)[i]?) (rename sl (wrapArgs lay args))) = order
  have nodup : order.toList.Nodup := hord ▸ dfsVars_nodup _ #[] List.nodup_nil
  have key : ∀ j (hj : j < order.size), ∃ s ∈ (wrapArgs lay args).vars, order[j] = sl s ∧
      (vs.map (· / 8)).getD (order.getD j 0) 0 = s / 8 ∧
      (vs.map fun v => (sortOfCode (v % 8)).getD .msg).getD (order.getD j 0) .msg = (sortOfCode (s % 8)).getD .msg ∧
      s % 8 ≤ 4 ∧ s / 8 < 2 ^ 40 := by
    intro j hj
    obtain ⟨x, hm, ex⟩ : ∃ x, x ∈ order ∧ order[j] = x := ⟨_, Array.getElem_mem hj, rfl⟩
    rw [← hord, mem_dfsVars'] at hm
    rcases hm with hm | hm
    · simp at hm
    rw [mem_normShallow', vars_rename'] at hm
    obtain ⟨s, hs, e⟩ := List.mem_map.mp hm
    rw [← ex] at e
    obtain ⟨lt, ev⟩ := hvs s hs
    obtain ⟨a, ha, hsa⟩ := vars_wrapArgs hs
    refine ⟨s, hs, e.symm, ?_, ?_, slots a ha s hsa⟩ <;>
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some, Array.getElem?_map,
        ← e, Array.getElem?_eq_getElem lt, Option.map_some, ev]
  refine ⟨fun j k hj hk hv => ?_, fun j hj => ?_⟩
  · obtain ⟨s, _, ej, nj, sj, cj, -⟩ := key j hj
    obtain ⟨t, _, ek, nk, sk, ck, -⟩ := key k hk
    simp only [Variable.mk.injEq] at hv
    rw [nj, nk, sj, sk] at hv
    have c := congrArg codeOfSort hv.2
    rw [codeOfSort_sortOfCode cj, codeOfSort_sortOfCode ck] at c
    have st : s = t := by
      have := Nat.div_add_mod s 8
      have := Nat.div_add_mod t 8
      omega
    subst st
    have e : order.toList[j]'(by simpa using hj) = order.toList[k]'(by simpa using hk) := by
      simp only [Array.getElem_toList, ej, ek]
    exact (nodup.getElem_inj).mp e
  · obtain ⟨s, _, _, nj, _, _, lt⟩ := key j hj
    rw [nj]
    have : (2 : Nat) ^ 40 < UInt64.size := by decide
    omega

end Order

end TamarinAlgebra.TheoryMaudeVariants
