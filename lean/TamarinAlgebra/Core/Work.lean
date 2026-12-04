/-!
# Work against a counter

A `Work α` computation spends work from a counter. Run with the counter `n`,
it gives its value and the counter it leaves, or `none` when the counter ran
out: the computation is exhausted. Each primitive step charges the counter
(`Work.charge`); `pure` and `bind` charge nothing.

Two facts hold of every computation, as fields of the structure: it never
leaves more than it received (`spent`), and a run that did not exhaust the
counter runs the same way with a larger one, leaving the extra (`framed`).
So the value of a run that was not exhausted does not depend on the counter
(`Work.run_mono`): a larger counter changes only whether the computation runs
out. The combinators below prove both facts once, so every computation built
from them has them.
-/
namespace TamarinAlgebra

/-- A computation that spends work from a counter: its value and the counter
left, or `none` when the counter ran out. -/
structure Work (α : Type) where
  run : Nat → Option (α × Nat)
  spent : ∀ {n a k}, run n = some (a, k) → k ≤ n
  framed : ∀ {n a k}, run n = some (a, k) → ∀ e, run (n + e) = some (a, k + e)

namespace Work
variable {α β σ : Type}

/-- `a`, charging nothing. -/
@[inline] protected def pure (a : α) : Work α where
  run n := some (a, n)
  spent h := by cases h; exact Nat.le_refl _
  framed h e := by cases h; rfl

/-- Run `m`, then `f` on its value with the counter `m` left. -/
@[inline] protected def bind (m : Work α) (f : α → Work β) : Work β where
  run n := match m.run n with
    | none => none
    | some (a, k) => (f a).run k
  spent {n b j} h := by
    split at h
    · cases h
    · rename_i a k first
      exact Nat.le_trans ((f a).spent h) (m.spent first)
  framed {n b j} h e := by
    split at h
    · cases h
    · rename_i a k first
      rw [m.framed first e]
      exact (f a).framed h e

instance : Monad Work where
  pure := Work.pure
  bind := Work.bind

@[simp] theorem run_pure (a : α) (n : Nat) : (pure a : Work α).run n = some (a, n) := rfl

theorem run_bind (m : Work α) (f : α → Work β) (n : Nat) :
    (m >>= f).run n = match m.run n with
      | none => none
      | some (a, k) => (f a).run k := rfl

/-- Spend `k` units of work: exhausted when fewer than `k` are left. -/
@[inline] def charge (k : Nat) : Work Unit where
  run n := if k ≤ n then some ((), n - k) else none
  spent h := by
    split at h
    · cases h; exact Nat.sub_le _ _
    · cases h
  framed {n a j} h e := by
    split at h
    · rename_i le
      cases h
      rw [ite_eq_left (Nat.le_trans le (Nat.le_add_right n e)), Nat.sub_add_comm le]
    · cases h

theorem run_charge (k n : Nat) :
    (charge k).run n = if k ≤ n then some ((), n - k) else none := rfl

/-- A run that did not exhaust the counter gives the same value with any larger
counter, and leaves the difference as well. -/
theorem run_mono {m : Work α} {n : Nat} {a : α} {k : Nat} (h : m.run n = some (a, k)) {n' : Nat}
    (le : n ≤ n') : m.run n' = some (a, k + (n' - n)) := by
  have := m.framed h (n' - n)
  rwa [Nat.add_sub_cancel' le] at this

/-! ## Searches over lists -/

/-- Whether `f` holds of every member, in order, stopping at the first member
where it fails. -/
def all (l : List α) (f : α → Work Bool) : Work Bool :=
  match l with
  | [] => pure true
  | a :: l => do if ← f a then all l f else pure false

/-- `all`, for a test whose value `true` proves `P` of the member. -/
def allP {P : α → Prop} (l : List α) (f : (a : α) → Work {b : Bool // b = true → P a}) :
    Work {b : Bool // b = true → ∀ a ∈ l, P a} :=
  match l with
  | [] => pure ⟨true, fun _ a mem => nomatch mem⟩
  | a :: l => do
    let ⟨here, ok⟩ ← f a
    if h : here = true then
      let ⟨rest, more⟩ ← allP l f
      pure ⟨rest, fun yes b mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ok h
        · exact more yes b mem⟩
    else pure ⟨false, fun no => nomatch no⟩

/-- `all`, for a test computing the value of `g`: its value is `l.all g`. -/
def allEq {g : α → Bool} (l : List α) (f : (a : α) → Work {b : Bool // b = g a}) :
    Work {b : Bool // b = l.all g} :=
  match l with
  | [] => pure ⟨true, rfl⟩
  | a :: l => do
    let ⟨here, ok⟩ ← f a
    if h : here = true then
      let ⟨rest, more⟩ ← allEq l f
      pure ⟨rest, by simp [List.all_cons, ← ok, h, more]⟩
    else pure ⟨false, by simp [List.all_cons, ← ok, h]⟩

/-! ## Loops -/

private def rounds (step : σ → Work (σ ⊕ β)) : Nat → σ → Nat → Option (β × Nat)
  | 0, _, _ => none
  | r + 1, s, n =>
    match n with
    | 0 => none
    | n + 1 =>
      match (step s).run n with
      | none => none
      | some (.inr b, k) => some (b, k)
      | some (.inl s', k) => rounds step r s' k

private theorem rounds_spent {step : σ → Work (σ ⊕ β)} {r : Nat} {s : σ} {n : Nat} {b : β} {k : Nat}
    (h : rounds step r s n = some (b, k)) : k ≤ n := by
  induction r generalizing s n with
  | zero => cases h
  | succ r ih =>
    cases n with
    | zero => cases h
    | succ n =>
      simp only [rounds] at h
      split at h
      · cases h
      · rename_i k' first
        cases h
        exact Nat.le_succ_of_le ((step s).spent first)
      · rename_i s' k' first
        exact Nat.le_succ_of_le (Nat.le_trans (ih h) ((step s).spent first))

private theorem rounds_framed {step : σ → Work (σ ⊕ β)} {r : Nat} {s : σ} {n : Nat} {b : β} {k : Nat}
    (h : rounds step r s n = some (b, k)) (more e : Nat) :
    rounds step (r + more) s (n + e) = some (b, k + e) := by
  induction r generalizing s n with
  | zero => cases h
  | succ r ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [Nat.add_right_comm r 1 more, Nat.add_right_comm n 1 e]
      simp only [rounds] at h ⊢
      split at h
      · cases h
      · rename_i k' first
        cases h
        rw [(step s).framed first e]
      · rename_i s' k' first
        rw [(step s).framed first e]
        exact ih h

/-- Repeat `step` from `s` until it gives `.inr b`, and give `b`. Each round
charges one unit before its step, so the loop ends when the counter runs out
if not before. -/
def loop (step : σ → Work (σ ⊕ β)) (s : σ) : Work β where
  run n := rounds step n s n
  spent h := rounds_spent h
  framed h e := rounds_framed h e e

/-! ## Results -/

/-- The value of a run with the counter `n`, `none` when it ran out. -/
def eval (m : Work α) (n : Nat) : Option α := (m.run n).map Prod.fst

theorem eval_mono {m : Work α} {n : Nat} {a : α} (h : m.eval n = some a) {n' : Nat} (le : n ≤ n') :
    m.eval n' = some a := by
  unfold eval at h ⊢
  cases hr : m.run n with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨a', k⟩ := p
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h
    simp [run_mono hr le]

/-- Whether a test passes with the counter `n`: it ran to its end and its
value is `true`. -/
def passes {P : Prop} (m : Work {b : Bool // b = true → P}) (n : Nat) : Bool :=
  match m.eval n with
  | some b => b.val
  | none => false

theorem passes_sound {P : Prop} {m : Work {b : Bool // b = true → P}} {n : Nat} (h : m.passes n = true) : P := by
  unfold passes at h
  split at h
  · rename_i b _
    exact b.property h
  · cases h

/-- A test that passes with some counter passes with every larger one. -/
theorem passes_mono {P : Prop} {m : Work {b : Bool // b = true → P}} {n n' : Nat} (h : m.passes n = true)
    (le : n ≤ n') : m.passes n' = true := by
  unfold passes at h ⊢
  split at h
  · rename_i b hb
    rw [eval_mono hb le]
    exact h
  · cases h


/-- A test that passes with every counter. -/
def Always {P : Prop} (m : Work {b : Bool // b = true → P}) : Prop :=
  ∀ n, ∃ v k, m.run n = some (v, k) ∧ v.val = true

theorem passes_of_always {P : Prop} {m : Work {b : Bool // b = true → P}} (h : m.Always) (n : Nat) :
    m.passes n = true := by
  obtain ⟨v, k, run, yes⟩ := h n
  simp [passes, eval, run, yes]

theorem always_pure {P : Prop} (p : true = true → P) : (pure ⟨true, p⟩ : Work {b : Bool // b = true → P}).Always :=
  fun n => ⟨⟨true, p⟩, n, rfl, rfl⟩

/-- `allP` passes with every counter when each test does. -/
theorem allP_always {P : α → Prop} {l : List α} {f : (a : α) → Work {b : Bool // b = true → P a}}
    (h : ∀ a ∈ l, (f a).Always) : (allP l f).Always := by
  induction l with
  | nil => intro n; exact ⟨⟨true, fun _ a mem => nomatch mem⟩, n, rfl, rfl⟩
  | cons a l ih =>
    intro n
    obtain ⟨⟨here, ok⟩, k, first, yes⟩ := h a List.mem_cons_self n
    cases yes
    obtain ⟨⟨rest, more⟩, j, after, yes'⟩ := ih (fun b mem => h b (List.mem_cons_of_mem _ mem)) k
    cases yes'
    refine ⟨⟨true, fun _ b mem => ?_⟩, j, ?_, rfl⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ok rfl
      · exact more rfl b mem
    · simp only [allP, run_bind, first, ↓reduceDIte, after]
      rfl

end Work
end TamarinAlgebra
