import TamarinAlgebra.Wire.SessionTableWire
import TamarinAlgebra.Spec.Wire.Theory

/-!
# Further rows appended to a variant check call

A reply of the Maude variants export extends the further rows of the call.
Decoded with the extended rows, the table and the observations of the call
are those decoded without them (`input_extend`): rows of a block name only
earlier rows of the block, so appending rows changes no earlier term, and an
observation that decoded named a row of the call.
-/
namespace TamarinAlgebra.SessionVariantCheckWire
open TotalUnifyWire TableAmbient SessionWire

theorem foldlM_push_size {α β : Type} (g : Array β → α → Option β) :
    ∀ (l : List α) (acc out : Array β), l.foldlM (fun acc r => do return acc.push (← g acc r)) acc = some out →
      ∃ rest : Array β, out = acc ++ rest ∧ rest.size = l.length
  | [], acc, out, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact ⟨#[], by simp [h], rfl⟩
  | r :: l, acc, out, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨acc', ⟨b, hb, rfl⟩, hl⟩ := h
    obtain ⟨rest, rfl, hs⟩ := foldlM_push_size g l _ _ hl
    exact ⟨#[b] ++ rest, by simp, by simp [hs, Nat.add_comm]⟩

theorem graph_size {ds : Array UInt64} {ns : Array (Array UInt64)} {d : Dictionary} {ts : Array (Term d.sig)}
    (h : graph ds ns = some ⟨d, ts⟩) : ts.size = ns.size := by
  unfold graph at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨decls, _, ts', hts, heq⟩ := h
  cases heq
  rw [← Array.foldlM_toList] at hts
  obtain ⟨rest, rfl, hs⟩ := foldlM_push_size _ ns.toList #[] _ hts
  simp [hs]

theorem extend_append {d : Dictionary} (base : Array (Term d.sig)) (A B : Array (Array UInt64))
    {more : Array (Term (sig d))} (h : extend base (A ++ B) = some more) :
    ∃ front rest, extend base A = some front ∧ more = front ++ rest ∧ front.size = A.size := by
  unfold extend at h
  rw [Array.foldlM_append] at h
  obtain ⟨front, hf, hb⟩ := Option.bind_eq_some_iff.mp h
  rw [← Array.foldlM_toList] at hb
  obtain ⟨rest, rfl, _⟩ := foldlM_push_size _ B.toList front more hb
  have hf' := hf
  rw [← Array.foldlM_toList] at hf'
  obtain ⟨r0, hr0, hs⟩ := foldlM_push_size _ A.toList #[] front hf'
  exact ⟨front, rest, hf, rfl, by simp [hr0, hs]⟩

theorem fetch_append {d : Dictionary} {base : Array (Term d.sig)} {front rest : Array (Term (sig d))} {i : Nat}
    {t : Term (sig d)} (h : fetch base front i = some t) : fetch base (front ++ rest) i = some t := by
  unfold fetch at h ⊢
  split
  · next hi => simp only [hi, ↓reduceDIte] at h; exact h
  · next hi =>
    simp only [hi, ↓reduceDIte] at h
    have lt : i - base.size < front.size := by
      rcases Nat.lt_or_ge (i - base.size) front.size with l | g
      · exact l
      · rw [Array.getElem?_eq_none g] at h; cases h
    rw [Array.getElem?_append_left lt]
    exact h

theorem moveRows_append (off : Nat) (A B : Array (Array UInt64)) :
    ∃ C, Theory.moveRows off (A ++ B) = Theory.moveRows off A ++ C := by
  unfold Theory.moveRows
  rw [Array.mapIdx_append]
  exact ⟨_, rfl⟩

theorem mapM_map_some {α β γ : Type} {f0 f1 : α → Option γ} {p0 p1 : β → α} :
    ∀ (l : List β) (out : List γ), (l.map p0).mapM f0 = some out →
      (∀ x ∈ l, ∀ y, f0 (p0 x) = some y → f1 (p1 x) = some y) → (l.map p1).mapM f1 = some out
  | [], out, h, _ => by simpa using h
  | x :: l, out, h, each => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    exact ⟨y, each x (by simp) y hy, ys, mapM_map_some l ys hys fun z hz => each z (by simp [hz]), rfl⟩

/-- Appending further rows keeps the decoded table and observations, while the
indices of the call stay below `2^64`. -/
theorem input_extend {ds : Array UInt64} {ns : Array (Array UInt64)} {es : Array UInt64}
    {A B : Array (Array UInt64)} {roots : Array UInt64} {fam : Array (Array UInt64)}
    (small : ns.size + (A ++ B).size < UInt64.size)
    {d : Dictionary} {rs : Problem d.sig} {q : List (Term (sig d))} {m0 : List (Substitution (sig d))}
    (h0 : input ds ns es (Theory.moveRows ns.size A) (roots.map (Theory.place ns.size A.size)) #[] =
      some ⟨d, rs, q, m0⟩)
    {r} (h1 : input ds ns es (Theory.moveRows ns.size (A ++ B)) (roots.map (Theory.place ns.size (A ++ B).size))
      fam = some r) :
    ∃ ms, r = ⟨d, rs, q, ms⟩ := by
  unfold input at h0 h1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h0 h1
  obtain ⟨⟨d0, ts0⟩, hg0, rules0, hr0, ext0, he0, obs0, ho0, mem0, _, heq0⟩ := h0
  obtain ⟨⟨d1, ts1⟩, hg1, rules1, hr1, ext1, he1, obs1, ho1, mem1, _, rfl⟩ := h1
  rw [hg0] at hg1
  cases hg1
  rw [hr0] at hr1
  cases hr1
  have size := graph_size hg0
  obtain ⟨C, hC⟩ := moveRows_append ns.size A B
  rw [hC] at he1
  obtain ⟨front, rest, hf, rfl, fsize⟩ := extend_append ts0 _ C he1
  rw [he0] at hf
  cases hf
  have msize : (Theory.moveRows ns.size A).size = A.size := by simp [Theory.moveRows]
  have bsize : A.size ≤ (A ++ B).size := by simp
  have hu : UInt64.size = 18446744073709551616 := rfl
  have obs : obs1 = obs0 := by
    rw [Array.toList_map] at ho0 ho1
    have := mapM_map_some (f0 := fun (id : UInt64) => fetch ts0 ext0 id.toNat)
      (f1 := fun (id : UInt64) => fetch ts0 (ext0 ++ rest) id.toNat) roots.toList obs0 ho0 (by
        intro x _ y hy
        simp only at hy ⊢
        by_cases lt : x.toNat < A.size
        · have e0 : (Theory.place ns.size A.size x).toNat = ns.size + x.toNat := by
            unfold Theory.place
            rw [Nat.min_eq_left (Nat.le_of_lt lt)]
            exact UInt64.toNat_ofNat_of_lt' (by omega)
          have e1 : (Theory.place ns.size (A ++ B).size x).toNat = ns.size + x.toNat := by
            unfold Theory.place
            rw [Nat.min_eq_left (by omega)]
            exact UInt64.toNat_ofNat_of_lt' (by omega)
          rw [e0] at hy
          rw [e1]
          exact fetch_append hy
        · exfalso
          have e0 : (Theory.place ns.size A.size x).toNat = ns.size + A.size := by
            unfold Theory.place
            rw [Nat.min_eq_right (by omega)]
            exact UInt64.toNat_ofNat_of_lt' (by omega)
          rw [e0] at hy
          unfold fetch at hy
          rw [dite_eq_right_of_eq_false (by simp; omega), Array.getElem?_eq_none (by omega)] at hy
          cases hy)
    rw [ho1] at this
    exact Option.some.inj this
  subst obs
  simp only [Sigma.mk.injEq] at heq0
  obtain ⟨rfl, heq0⟩ := heq0
  simp only [heq_eq_eq, Prod.mk.injEq] at heq0
  obtain ⟨rfl, rfl, rfl⟩ := heq0
  exact ⟨mem1, rfl⟩

end TamarinAlgebra.SessionVariantCheckWire
