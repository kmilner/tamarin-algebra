import TamarinAlgebra.Maude.Variants.MaudeVariantsSemantics

/-!
# The positions of one narrowing step

`At t path node`: `node` is the subterm of `t` at `path`, read as `rebuild`
reads paths (an index into the runs of an AC node). The positions that
`positions` lists are exactly these, with their paths reversed.
-/
namespace TamarinAlgebra.MaudeVariants
open MaudeUnify Rewriting

variable {y : Syms}

/-- `node` is the subterm of `t` at `path`, as `rebuild` and `kids` read
paths. -/
inductive At : D y → List Nat → D y → Prop
  | here (t : D y) : At t [] t
  | free {f : Nat} {args : List (D y)} {j : Nat} {a : D y} {rest : List Nat} {node : D y} :
      args[j]? = some a → At a rest node → At (.free f args) (j :: rest) node
  | left {f : Nat} {a b : D y} {rest : List Nat} {node : D y} :
      At a rest node → At (.comm f a b) (0 :: rest) node
  | right {f : Nat} {a b : D y} {rest : List Nat} {node : D y} :
      At b rest node → At (.comm f a b) (1 :: rest) node
  | ac {f : Nat} {args : List (D y)} {j : Nat} {a : D y} {m : Nat} {rest : List Nat} {node : D y} :
      (runsOf args)[j]? = some (a, m) → At a rest node → At (.ac f args) (j :: rest) node

theorem At.append {t d a : D y} {p q : List Nat} (h : At t p d) (k : At d q a) : At t (p ++ q) a := by
  induction h with
  | here => exact k
  | free hj _ ih => exact .free hj (ih k)
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
  | ac hj _ ih => exact .ac hj (ih k)

theorem mem_kids {p : List Nat} {d : D y} {q : List Nat} {a : D y} (h : (q, a) ∈ kids p d) :
    ∃ j, q = j :: p ∧ At d [j] a := by
  unfold kids at h
  split at h
  · obtain ⟨⟨b, j⟩, hb, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨j, rfl, .free (List.mem_zipIdx_iff_getElem?.mp hb) (.here _)⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, rfl, .left (.here _)⟩
    · exact ⟨1, rfl, .right (.here _)⟩
  · obtain ⟨⟨⟨b, m⟩, j⟩, hb, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨j, rfl, .ac (List.mem_zipIdx_iff_getElem?.mp hb) (.here _)⟩
  · simp at h

theorem kids_of_at {p : List Nat} {d : D y} {j : Nat} {q : List Nat} {node : D y} (h : At d (j :: q) node) :
    ∃ a, (j :: p, a) ∈ kids p d ∧ At a q node := by
  cases h with
  | free hj k => exact ⟨_, List.mem_map.mpr ⟨(_, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩, k⟩
  | left k => exact ⟨_, by simp [kids], k⟩
  | right k => exact ⟨_, by simp [kids], k⟩
  | ac hj k => exact ⟨_, List.mem_map.mpr ⟨((_, _), j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩, k⟩

theorem positions_go_acc (t : D y) :
    ∀ n (level acc : Array (List Nat × D y)) x, x ∈ acc → x ∈ positions.go n level acc
  | 0, _, _, _, h => by simpa [positions.go] using h
  | n + 1, level, acc, x, h => by
    unfold positions.go
    split
    · exact h
    · exact positions_go_acc t n _ _ x (Array.mem_append_left _ h)

theorem positions_go_sound (t : D y) :
    ∀ n (level acc : Array (List Nat × D y)), (∀ x ∈ level, At t x.1.reverse x.2) →
      (∀ x ∈ acc, At t x.1.reverse x.2) → ∀ x ∈ positions.go n level acc, At t x.1.reverse x.2
  | 0, _, _, _, hacc, x, h => by simp only [positions.go] at h; exact hacc x h
  | n + 1, level, acc, hl, hacc, x, h => by
    unfold positions.go at h
    split at h
    · exact hacc x h
    · refine positions_go_sound t n _ _ ?_ ?_ x h
      · intro z hz
        obtain ⟨w, hw, hz⟩ := Array.mem_flatMap.mp hz
        obtain ⟨j, hq, hk⟩ := mem_kids (List.mem_toArray.mp hz)
        rw [hq, List.reverse_cons]
        exact (hl w hw).append hk
      · intro z hz
        rcases Array.mem_append.mp hz with hz | hz
        · exact hacc z hz
        · exact hl z hz

theorem mem_positions_sound {t node : D y} {p : List Nat} (h : (p, node) ∈ positions t) :
    At t p.reverse node :=
  positions_go_sound t _ _ _ (fun x hx => by
    simp only [List.mem_toArray, List.mem_singleton] at hx
    subst hx; exact .here t) (fun x hx => by simp at hx) _ h

theorem positions_go_complete (t : D y) :
    ∀ n (level acc : Array (List Nat × D y)), ∀ x ∈ level, ∀ q node, At x.2 q node → q.length < n →
      (q.reverse ++ x.1, node) ∈ positions.go n level acc
  | 0, _, _, _, _, _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | n + 1, level, acc, (p, d), hx, q, node, hat, hq => by
    unfold positions.go
    split
    · next he => simp [Array.isEmpty_iff.mp he] at hx
    · cases q with
      | nil =>
        cases hat
        exact positions_go_acc t n _ _ _ (Array.mem_append_right _ hx)
      | cons j q =>
        obtain ⟨a, ha, hat'⟩ := kids_of_at (p := p) hat
        have mem : (j :: p, a) ∈ level.flatMap fun (p, d) => (kids p d).toArray :=
          Array.mem_flatMap.mpr ⟨(p, d), hx, List.mem_toArray.mpr ha⟩
        have := positions_go_complete t n _ (acc ++ level) _ mem q node hat'
          (by simp only [List.length_cons] at hq; omega)
        simpa [List.reverse_cons, List.append_assoc] using this

mutual
theorem size_lt_list : ∀ {args : List (D y)} {a : D y}, a ∈ args → Dag.size a ≤ Dag.sizeList args
  | [], _, h => absurd h List.not_mem_nil
  | b :: bs, a, h => by
    rw [Dag.sizeList]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := size_lt_list h; omega
end

theorem mem_of_runsOf : ∀ {args : List (D y)} {a : D y} {m : Nat}, (a, m) ∈ runsOf args → a ∈ args
  | [], _, _, h => by simp [runsOf] at h
  | d :: ds, a, m, h => by
    unfold runsOf at h
    split at h
    · next e k rest hr =>
      split at h
      · next hb =>
        rcases List.mem_cons.mp h with he | h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact List.mem_cons_of_mem _ (mem_of_runsOf (m := k) (by rw [hr]; exact List.mem_cons_self))
        · exact List.mem_cons_of_mem _ (mem_of_runsOf (by rw [hr]; exact List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.mp h with he | h
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_runsOf (by rw [hr]; exact h))
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact List.mem_cons_self

theorem At.size_le {t node : D y} {q : List Nat} (h : At t q node) : q.length + Dag.size node ≤ Dag.size t := by
  induction h with
  | here => simp
  | free hj _ ih =>
    have := size_lt_list (List.mem_of_getElem? hj)
    simp only [Dag.size, List.length_cons]; omega
  | left _ ih => simp only [Dag.size, List.length_cons]; omega
  | right _ ih => simp only [Dag.size, List.length_cons]; omega
  | ac hj _ ih =>
    have := size_lt_list (mem_of_runsOf (List.mem_of_getElem? hj))
    simp only [Dag.size, List.length_cons]; omega

theorem mem_positions_complete {t node : D y} {q : List Nat} (h : At t q node) :
    (q.reverse, node) ∈ positions t := by
  have := positions_go_complete t (Dag.size t + 1) #[([], t)] #[] ([], t) (by simp) q node h
    (by have := h.size_le; have := Dag.size_pos node; omega)
  simpa [positions] using this

end TamarinAlgebra.MaudeVariants
