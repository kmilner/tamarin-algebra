import TamarinAlgebra.Unify.Mixed.MixedConstructorRows
import TamarinAlgebra.Rewrite.Tables.CheckedReduction
import TamarinAlgebra.Variants.Narrowing.TableNarrowing
import TamarinAlgebra.Unify.Mixed.MixedUnification
import TamarinAlgebra.Variants.Narrowing.FrontierWork
import TamarinAlgebra.Core.Work

/-! Ground outputs of competing constructor-pattern rules can require
further rewriting. Check the finitely many fixed output terms against the
whole table, then lift their agreement to every normalized substitution. -/
namespace TamarinAlgebra.ConstructorRows
open Rewriting ConstructorVariants ContextualReduction
variable {s : Signature} {rs : Problem s} {r : Equation s}

structure GroundRow (rs : Problem s) (r : Equation s) : Prop where
  pattern : Pattern rs r.lhs
  ground : r.rhs.Ground
  results : r ∈ rs → (∀ q ∈ rs, Application q.lhs) → ∃ v, ∀ (σ : Substitution s) z, AtRoot (ruleRoot rs) (σ.apply r.lhs) z →
    ∀ u, Reduces (ruleRoot rs) z u → Normal (ruleRoot rs) u → EquivB u v

theorem GroundRow.subterm (ok : GroundRow rs r) (_mem : r ∈ rs) : SubtermVariants.Row r := by
  have pat := ok.pattern
  cases h : r.lhs <;> simp [SubtermVariants.Row,Pattern,h,ok.ground] at *

theorem GroundRow.unique (ok : GroundRow rs r) (mem : r ∈ rs) (apps : ∀ q ∈ rs, Application q.lhs)
    (σ : Substitution s) (norm : Normalized (ruleRoot rs) σ) {a b}
    (left : NormalForm (ruleRoot rs) (σ.apply r.lhs) a) (right : NormalForm (ruleRoot rs) (σ.apply r.lhs) b) :
    EquivB a b := by
  obtain ⟨v,all⟩ := ok.results mem apps
  have fire : StepModulo (ruleRoot rs) (σ.apply r.lhs) (σ.apply r.rhs) :=
    ⟨_,_,.refl _,.root ⟨r,mem,σ,rfl,rfl⟩,.refl _⟩
  have endpoint {u} (nf : NormalForm (ruleRoot rs) (σ.apply r.lhs) u) : EquivB u v := by
    rcases RootNarrowing.firstStep nf.1 with same | ⟨z,st,tail⟩
    · exact (((normal_equiv _ same).mpr nf.2.1) _ fire).elim
    exact all σ z (root_of_pattern apps σ norm ok.pattern st) u tail nf.2.1
  exact (endpoint left).trans (endpoint right).symm

private theorem ground_of_empty {t : Term s} (h : t.variables.isEmpty) : t.Ground :=
  fun w occ => (List.eq_nil_iff_forall_not_mem.mp (List.isEmpty_iff.mp h) w) ((Term.mem_variables ..).mpr occ)

variable [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- A closed constructor expression is already irreducible in the whole
table. Other fixed outputs can use the bounded all-path reduction check, to
the depth `depth` gives each term. -/
private def agrees (rs : Problem s) (v : Term s) (depth : Term s → Nat) (t : Term s) : Bool :=
  if constructorPattern rs t then t == v || ReferenceMatching.equal t v
  else CheckedReduction.agrees rs v (depth t) t

private theorem agrees_sound (scope : ReferenceReduction.Bound rs) (apps : ∀ q ∈ rs, Application q.lhs)
    {t v depth u} (ok : agrees rs v depth t) (path : Reduces (ruleRoot rs) t u) (nf : Normal (ruleRoot rs) u) :
    EquivB u v := by
  unfold agrees at ok
  split at ok
  · rename_i pat
    have normal := (constructor_normal rs apps).2 t ((constructorPattern_iff ..).mp pat)
      Substitution.identity (constructor_normal rs apps).1
    rw [Substitution.apply_identity] at normal
    have eq : EquivB t v := (Bool.or_eq_true_iff.mp ok).elim
      (fun h => eq_of_beq h ▸ .refl _) ((ReferenceMatching.equal_iff ..).mp)
    exact (normal_reduces_equiv path normal).symm.trans eq
  · exact CheckedReduction.agrees_sound scope v _ t u ok path nf

/-- Each same-head competitor can certify its fixed output without unification.
The remaining pairs enter narrowing. All ground endpoint checks use the
complete active table. -/
private def pairResults (rs : Problem s) (r q : Equation s) (v : Term s) (depth : Term s → Nat) : Bool :=
  !headEq (head q.lhs) (head r.lhs) ||
  (q.rhs.variables.isEmpty && agrees rs v depth q.rhs) ||
  (if scope : CheckedReduction.rangeBound [q] then
    (TableNarrowing.roots MixedUnification.verified ((CheckedReduction.rangeBound_iff [q]).mp scope) [] r.lhs).all
      fun b => b.value.variables.isEmpty && agrees rs v depth b.value
  else false)

/-- Only competing instances of these very constructor patterns need agree.
The complete ordinary unifier supplies the overlaps modulo C/AC. A competing
rule may return a variable that the overlap specializes to a ground value.
Each reduction has the depth `depth` gives its term. -/
def groundRow (rs : Problem s) (depth : Term s → Nat) (r : Equation s) : Bool :=
  pattern rs r.lhs && r.rhs.variables.isEmpty &&
    (if constructorPattern rs r.rhs then some r.rhs else CheckedReduction.choose rs (depth r.rhs) r.rhs).any fun v =>
      rs.all fun q => pairResults rs r q v depth

theorem groundRow_sound (scope : ReferenceReduction.Bound rs) {depth}
    (accepted : groundRow rs depth r) : GroundRow rs r := by
  simp only [groundRow,Bool.and_eq_true] at accepted
  obtain ⟨⟨pat,clean⟩,all⟩ := accepted
  refine ⟨(pattern_iff ..).mp pat,ground_of_empty clean,fun mem apps => ?_⟩
  generalize h : (if constructorPattern rs r.rhs then some r.rhs
    else CheckedReduction.choose rs (depth r.rhs) r.rhs) = choice at all
  cases choice with
  | none => contradiction
  | some v =>
    refine ⟨v,?_⟩
    rintro σ z ⟨_,_,pre,⟨q,hq,τ,rfl,rfl⟩,post⟩ u path nf
    have same := (instance_head q (apps q hq) τ).symm.trans (pre.head_eq.symm.trans (instance_head r (apps r mem) σ))
    have pair := List.all_eq_true.mp all q hq
    simp only [pairResults,(headEq_iff (head q.lhs) (head r.lhs)).mpr same,
      Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at pair
    rcases pair with ⟨clean,result⟩ | overlaps
    · rw [(ground_of_empty clean).apply_eq τ] at post
      exact agrees_sound scope apps result ((Reduces.basis post).trans path) nf
    · have localScope : ReferenceReduction.Bound [q] := by
        intro t ht; obtain rfl := List.mem_singleton.mp ht; exact scope _ hq
      rw [dite_eq_left ((CheckedReduction.rangeBound_iff [q]).mpr localScope)] at overlaps
      have fire : AtRoot (ruleRoot [q]) (σ.apply r.lhs) z :=
        ⟨_,_,pre,⟨q,List.mem_cons_self,τ,rfl,rfl⟩,post⟩
      obtain ⟨b,hb,δ,_,fit⟩ := TableNarrowing.roots_cover MixedUnification.verified localScope [] r.lhs σ fire
      obtain ⟨fixed,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp overlaps b hb)
      rw [(ground_of_empty fixed).apply_eq δ] at fit
      exact agrees_sound scope apps ok ((Reduces.basis fit.symm).trans path) nf

/-- A rule over constructor patterns whose result is a closed constructor
expression passes when every rule with its head returns that expression. No
unification and no reduction is needed for it. -/
theorem groundRow_of_constant {depth} (pat : Pattern rs r.lhs) (closed : r.rhs.variables.isEmpty = true)
    (inert : Inert rs r.rhs) (same : ∀ q ∈ rs, head q.lhs = head r.lhs → q.rhs = r.rhs) :
    groundRow rs depth r = true := by
  have ctor := (constructorPattern_iff rs r.rhs).mpr inert
  unfold groundRow
  simp only [(pattern_iff rs r.lhs).mpr pat,closed,ctor,Bool.and_self,↓reduceIte,Option.any_some,
    Bool.true_and,List.all_eq_true]
  intro q hq
  unfold pairResults
  by_cases at_head : head q.lhs = head r.lhs
  · have value := same q hq at_head
    have agreed : agrees rs r.rhs depth q.rhs = true := by
      unfold agrees
      rw [value]
      simp [ctor]
    rw [value] at agreed
    simp [value,closed,agreed]
  · simp [(headEq_false _ _).mpr at_head]


/-- A rule over constructor patterns whose result is a closed constructor
expression that every rule with its head returns. `groundRow` passes it at
every depth with no reduction and no unification (`groundRow_of_constantRow`). -/
def constantRow (rs : Problem s) (r : Equation s) : Bool :=
  pattern rs r.lhs && r.rhs.variables.isEmpty && constructorPattern rs r.rhs &&
    rs.all fun q => !headEq (head q.lhs) (head r.lhs) || q.rhs == r.rhs

theorem groundRow_of_constantRow {depth} (ok : constantRow rs r) : groundRow rs depth r = true := by
  simp only [constantRow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at ok
  obtain ⟨⟨⟨pat, closed⟩, inert⟩, same⟩ := ok
  exact groundRow_of_constant ((pattern_iff ..).mp pat) closed ((constructorPattern_iff ..).mp inert)
    fun q hq at_head => (same q hq).resolve_left (by simp [(headEq_iff ..).mpr at_head])

/-! ### In the work counter

`groundRowWork` computes `groundRow` and charges the work counter for each
term a reduction visits (`CheckedReduction.agreesWork`) and for each
unification of two left sides (`FrontierWork.rootPairCost`). -/

private def agreesWork (rs : Problem s) (v : Term s) (depth : Term s → Nat) (t : Term s) :
    Work {b : Bool // b = agrees rs v depth t} :=
  if pat : constructorPattern rs t then pure ⟨t == v || ReferenceMatching.equal t v, by simp [agrees, pat]⟩
  else do
    let ⟨b, e⟩ ← CheckedReduction.agreesWork rs v (depth t) t
    pure ⟨b, by simp [agrees, pat, e]⟩

private def pairResultsWork (rs : Problem s) (r q : Equation s) (v : Term s) (depth : Term s → Nat) :
    Work {b : Bool // b = pairResults rs r q v depth} :=
  if other : !headEq (head q.lhs) (head r.lhs) then pure ⟨true, by simp [pairResults, other]⟩
  else do
    let ⟨fixed, e⟩ ← (if closed : q.rhs.variables.isEmpty then do
        let ⟨x, e⟩ ← agreesWork rs v depth q.rhs
        pure ⟨x, by simp [closed, e]⟩
      else pure ⟨false, by simp [closed]⟩ :
        Work {b : Bool // b = (q.rhs.variables.isEmpty && agrees rs v depth q.rhs)})
    if yes : fixed then pure ⟨true, by simp [pairResults, ← e, yes]⟩
    else do
      Work.charge (FrontierWork.rootPairCost r.lhs q.lhs)
      if scope : CheckedReduction.rangeBound [q] then
        let ⟨b, e'⟩ ← Work.allEq (g := fun b => b.value.variables.isEmpty && agrees rs v depth b.value)
          (TableNarrowing.roots MixedUnification.verified ((CheckedReduction.rangeBound_iff [q]).mp scope) [] r.lhs)
          fun b => if closed : b.value.variables.isEmpty then do
              let ⟨x, e⟩ ← agreesWork rs v depth b.value
              pure ⟨x, by simp [closed, e]⟩
            else pure ⟨false, by simp [closed]⟩
        pure ⟨b, by simp only [Bool.not_eq_true'] at other; simp [pairResults, ← e, yes, other, scope, e']⟩
      else pure ⟨false, by simp only [Bool.not_eq_true'] at other; simp [pairResults, ← e, yes, other, scope]⟩

/-- `groundRow`, in the work counter. -/
def groundRowWork (rs : Problem s) (depth : Term s → Nat) (r : Equation s) :
    Work {b : Bool // b = groundRow rs depth r} :=
  if shape : pattern rs r.lhs && r.rhs.variables.isEmpty then do
    let ⟨c, e⟩ ← (if inert : constructorPattern rs r.rhs then pure ⟨some r.rhs, by simp [inert]⟩
      else do
        let ⟨o, e⟩ ← CheckedReduction.chooseWork rs (depth r.rhs) r.rhs
        pure ⟨o, by simp [inert, e]⟩ :
        Work {o : Option (Term s) // o = if constructorPattern rs r.rhs then some r.rhs
          else CheckedReduction.choose rs (depth r.rhs) r.rhs})
    match c, e with
    | none, e => pure ⟨false, by simp [groundRow, shape, ← e]⟩
    | some v, e =>
      let ⟨b, e'⟩ ← Work.allEq rs fun q => pairResultsWork rs r q v depth
      pure ⟨b, by simp [groundRow, shape, ← e, e']⟩
  else pure ⟨false, by simp only [Bool.not_eq_true] at shape; simp [groundRow, shape]⟩

end TamarinAlgebra.ConstructorRows
