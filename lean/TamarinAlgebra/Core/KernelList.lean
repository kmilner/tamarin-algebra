/-!
# Merging and sorting lists in the kernel

`List.merge` recurses on a lexicographic measure and `List.mergeSort` calls it, so
the kernel cannot evaluate either on closed lists: well-founded recursion on any
measure other than one natural number is compiled with its proof behind
`Lean.opaqueId`, where the kernel stops. `decide +kernel` on a call that sorts or
merges therefore fails.

`merge` and `mergeSort` below are the same functions, recursing on one natural
number (the total length, the length), which the kernel unfolds. Each is proved
equal to its core counterpart, and its compiled code is core's tail-recursive
implementation (`@[csimp]`), the one a call of the core function compiles to.
-/
namespace TamarinAlgebra.KernelList

universe u

/-- `List.merge`, by recursion on the total length. -/
def merge {α : Type u} (xs ys : List α) (le : α → α → Bool) : List α :=
  match xs, ys with
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if le x y then x :: merge xs (y :: ys) le else y :: merge (x :: xs) ys le
termination_by xs.length + ys.length

theorem merge_eq {α : Type u} (xs ys : List α) (le : α → α → Bool) :
    merge xs ys le = List.merge xs ys le := by
  induction xs, ys using merge.induct (le := le) with
  | case1 ys => simp [merge]
  | case2 x xs => simp [merge]
  | case3 x xs y ys h ih => rw [merge, ih, List.cons_merge_cons]; simp [h]
  | case4 x xs y ys h ih => rw [merge, ih, List.cons_merge_cons]; simp [h]

@[csimp] theorem merge_eq_mergeTR : @merge = @List.MergeSort.Internal.mergeTR := by
  funext α xs ys le
  rw [merge_eq, List.MergeSort.Internal.merge_eq_mergeTR]

/-- `List.mergeSort`, by recursion on the length. -/
def mergeSort {α : Type u} (xs : List α) (le : α → α → Bool) : List α :=
  match xs with
  | [] => []
  | [a] => [a]
  | a :: b :: xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩
    have := by simpa using lr.2.2
    have := by simpa using lr.1.2
    merge (mergeSort lr.1 le) (mergeSort lr.2 le) le
termination_by xs.length

theorem mergeSort_eq {α : Type u} (xs : List α) (le : α → α → Bool) :
    mergeSort xs le = List.mergeSort xs le := by
  induction xs using mergeSort.induct with
  | case1 => simp [mergeSort]
  | case2 a => simp [mergeSort]
  | case3 a b xs lr _ _ ih1 ih2 =>
    rw [mergeSort, List.mergeSort]
    show merge (mergeSort lr.1 le) (mergeSort lr.2 le) le = _
    rw [ih1, ih2, merge_eq]

@[csimp] theorem mergeSort_eq_mergeSortTR₂ :
    @mergeSort = @List.MergeSort.Internal.mergeSortTR₂ := by
  funext α xs le
  rw [mergeSort_eq, List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂]

end TamarinAlgebra.KernelList
