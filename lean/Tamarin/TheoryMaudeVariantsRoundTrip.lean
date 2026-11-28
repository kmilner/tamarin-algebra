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

end RoundTrip

end Tamarin.TheoryMaudeVariants
