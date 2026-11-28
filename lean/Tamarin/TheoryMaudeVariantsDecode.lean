import Tamarin.TheoryMaudeVariantsBridge
import Tamarin.TheoryMaudeVariantsShape
import Tamarin.TheoryMaudeVariantsPre

/-!
# The two decoders of `answer` agree

`answer` reads the rows of a call twice: with the generator's decoder
(`decodeRows`, a variable `x<id>` of sort code `c` as the slot `8 * id + c`)
and with the decoder of the variant check (`SessionVariantCheckWire.input`).
Where both read a row, the generator's dag at the raw variables is the check's
term through `embT`, and the dag is clean and well formed over slots with a
sort code and a small identifier.
-/
namespace Tamarin.TheoryMaudeVariants
open Tamarin MaudeUnify MaudeVariants MaudeVariantsExport Rewriting TotalUnifyWire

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

example : True := trivial

end Rows

end Tamarin.TheoryMaudeVariants
