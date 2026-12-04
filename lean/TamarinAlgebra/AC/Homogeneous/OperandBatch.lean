import TamarinAlgebra.AC.Homogeneous.OperandAbstraction

/-! A flat residual batch contains column IDs, not AC terms. A column can stand for
any sorted term, including a shared compound containing variables. The only term
identity assumption is that looking up each supplied ID recovers that operand. -/
namespace TamarinAlgebra.OperandBatch
open ACSystem Homogeneous
variable {sig : Signature} {n : Nat} (base : Nat)

/-- AC has no empty product. A singleton side also represents an equation
between two existing operands that was absorbed into the batch. -/
structure Side (n : Nat) where
  first : Fin n
  rest : List (Fin n)

def Side.ids (s : Side n) := s.first :: s.rest

abbrev Row (n : Nat) := Side n × Side n

def column (f : sig.ACSym) (i : Fin n) : Variable := ⟨base + i.val, sig.acSort f⟩

def Side.abstract (s : Side n) (f : sig.ACSym) : ACSystem.Side :=
  ⟨column base f s.first, s.rest.map (column base f)⟩

def abstractRows (f : sig.ACSym) (rows : List (Row n)) : List ACSystem.Row :=
  rows.map fun (l,r) => ⟨l.abstract base f, r.abstract base f⟩

def used (rows : List (Row n)) := rows.flatMap fun (l,r) => l.ids ++ r.ids

theorem abstract_vars (f : sig.ACSym) (rows : List (Row n)) :
    variables (abstractRows base f rows) = (used rows).map (column base f) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨l,r⟩
    simpa only [abstractRows, variables, used, List.map_cons, List.flatMap_cons,
      List.map_append, Side.ids, ACSystem.Side.vars, Side.abstract] using
      congrArg ((l.ids.map (column base f) ++ r.ids.map (column base f)) ++ ·) ih

def operands (f : sig.ACSym) (term : Fin n → Term sig)
    (typed : ∀ i, HasSort (term i) (sig.acSort f)) : Substitution sig where
  image v := if h : base ≤ v.id ∧ v.id-base < n ∧ v.sort = sig.acSort f then term ⟨v.id-base,h.2.1⟩ else .var v
  support := List.ofFn (column (n := n) base f)
  outside v absent := by
    split
    · next h =>
      exfalso
      exact absent (List.mem_ofFn.mpr ⟨⟨v.id-base,h.2.1⟩, by
        cases v; simp only [column, Variable.mk.injEq]; exact ⟨Nat.add_sub_of_le h.1, h.2.2.symm⟩⟩)
    · rfl
  sorted v := by
    split
    · next h => exact Eq.mp (congrArg (HasSort (term ⟨v.id-base,h.2.1⟩)) h.2.2.symm) (typed _)
    · exact .var v

theorem operand_at (f : sig.ACSym) (term : Fin n → Term sig) (typed) (i : Fin n) :
    (operands base f term typed).image (column base f i) = term i := by simp [operands, column, i.isLt]

/-- The referenced operands are the factors obtained by flattening the original term
at this operator. Permutation admits arbitrary storage and traversal orders. -/
def Side.Represents [DecidableEq sig.ACSym] (s : Side n) (f : sig.ACSym)
    (term : Fin n → Term sig) (t : Term sig) : Prop :=
  (s.ids.map term).Perm (ACRepresentation.flatten f t)

inductive Represents [DecidableEq sig.ACSym] (f : sig.ACSym) (term : Fin n → Term sig) :
    List (Row n) → Problem sig → Prop where
  | nil : Represents f term [] []
  | cons {l r : Side n} {e : Equation sig} {rs es} :
      l.Represents f term e.lhs → r.Represents f term e.rhs →
      Represents f term rs es → Represents f term ((l,r)::rs) (e::es)

private theorem instantiate (f : sig.ACSym) (term : Fin n → Term sig) (typed) (s : Side n) :
    (operands base f term typed).apply ((s.abstract base f).term f) =
      ACRepresentation.fold f (term s.first) (s.rest.map term) := by
  rcases s with ⟨i,is⟩
  induction is generalizing i with
  | nil => exact operand_at base f term typed i
  | cons j js ih =>
    change Term.ac f ((operands base f term typed).image (column base f i)) _ = .ac f (term i) _
    rw [operand_at]
    exact congrArg _ (ih j)

private theorem represents_side [DecidableEq sig.ACSym] (f : sig.ACSym)
    (term : Fin n → Term sig) (typed) {s : Side n} {t : Term sig}
    (h : s.Represents f term t) : EquivB ((operands base f term typed).apply ((s.abstract base f).term f)) t := by
  obtain ⟨u, hu, equiv⟩ := ACRepresentation.flatten_correct f t
  exact (ACRepresentation.decode_perm f h _ _ (by rw [instantiate]; rfl) hu).trans equiv

/-- Substituting the compound operands back into the counted equations preserves every
solution of the selected equations, with arbitrary remaining work and retained bindings. -/
theorem selected_iff [DecidableEq sig.ACSym] (f : sig.ACSym) (term : Fin n → Term sig) (typed)
    {rows : List (Row n)} {selected} (layout : Represents f term rows selected) (δ : Substitution sig) :
    selected.Solves δ ↔ ((problem f (abstractRows base f rows)).substitute (operands base f term typed)).Solves δ := by
  induction layout with
  | nil => rfl
  | cons left right _ ih =>
    have hl := (represents_side base f term typed left).subst δ.image
    have hr := (represents_side base f term typed right).subst δ.image
    change (∀ eq ∈ _::_, _) ↔ (∀ eq ∈ _ :: _, _)
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_congr ⟨fun sol => hl.trans (sol.trans hr.symm), fun sol => hl.symm.trans (sol.trans hr)⟩ ih

end TamarinAlgebra.OperandBatch
