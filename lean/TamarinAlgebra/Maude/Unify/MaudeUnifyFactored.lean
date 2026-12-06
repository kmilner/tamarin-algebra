import TamarinAlgebra.Maude.Unify.MaudeUnifyExport
import TamarinAlgebra.Unify.FreeFactoring
import TamarinAlgebra.Maude.Unify.MaudeUnifySparse

/-!
# The Maude backend's unification, as one proved generator

The Maude backend of the prover unifies in two steps: its own free unifier
(`unifyLTermFactored` of the Haskell prover) binds variables and decomposes
free applications, and delays every equation it cannot settle; Maude then
unifies the delayed equations, with the free unifier's bindings applied, and
the backend composes each of Maude's unifiers with those bindings.

`run` does the same on the query of an ordinary unification packet
(`TotalUnifyWire.input`): `factor` is the free unifier, written so that each
step is a step of `FactoredUnification.Trace`, and the port of Maude's
algorithm (`MaudeUnify.portSolveWith`) unifies the equations it leaves (as `unifyS`, `portSolveWithS`). The
answers are the port's composed with the bindings, written as a reply of the
total unifier (`TotalUnifyWire.pack`). Whatever the caller's rank words, they
form a complete, sound, domain-restricted family of unifiers of the query
(`run_valid`): `FactoredUnification.Trace.correctIn` lifts the port's complete
family of the delayed equations (`MaudeUnify.portSolveWith_spec`).

The rank words steer only which family is listed, in which order. Rows 0 to 5
are those of `MaudeUnifyExport`. The others are read by query variable or name
identifier, an entry that is missing counting as 0:

* row 6: the code of the name of each variable, by identifier (the `N` of the
  Maude variable `xN` the backend writes for it);
* row 7: the argument of the name constant of each name, by identifier (the
  `k` of `p(k)`);
* row 8: the place of each variable in the backend's order of variables, by
  identifier, which orients a binding between two variables of one sort;
* row 9: a nonzero word 0 when the backend's free unifier is not run.

Where the free unifier of the backend finds no unifier, the equation that has
none is delayed instead, so the port finds none either. Nothing here depends
on the rank words being the backend's.
-/
namespace TamarinAlgebra.MaudeUnify
variable {s : Signature} [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] [DecidableEq s.Atom]

/-- `portSolveWith`, running the port as `unifyS`. -/
def portSolveWithS [Interrupt] (r : Ranks s) (vs : List Variable) (k : Nat) (p : Problem s)
    (hv : ∀ v, p.Occurs v → v ∈ vs) (avoid : List Variable) : Option (List (Substitution s)) :=
  let base := VariablePermutation.freshBound (avoid ++ vs)
  match h : unifyS r k (sortsOf vs) (dagsOf r vs p) with
  | .ok answers => some (Interrupt.map (fun ⟨ans, ha⟩ =>
      Substitution.fromBindings (vs.map fun v => (v, answerImage vs base ans v)) (by
        intro v t hm
        obtain rfl := Interrupt.eq_never ‹Interrupt›
        obtain ⟨w, hw, e⟩ := List.mem_map.mp hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have hi : vs.idxOf w < (sortsOf vs).length := by
          rw [sortsOf, List.length_map]; exact List.idxOf_lt_length_of_mem hw
        have h' := (unifyS_eq r k (sortsOf vs) (dagsOf r vs p)).symm.trans h
        have := (unify_sound r k (sortsOf vs) (dagsOf r vs p) (fit_dagsOf r vs p hv) h' ha).2.1
          (fun j => .var (outVar base ans j)) (fun j => .var _) (vs.idxOf w) hi
        simpa [sortsOf, List.getElem_idxOf, answerImage] using this)) answers.attach)
  | .fail => some []
  | .gaveUp => none

theorem portSolveWithS_eq [Interrupt] (r : Ranks s) (vs : List Variable) (k : Nat) (p : Problem s)
    (hv : ∀ v, p.Occurs v → v ∈ vs) (avoid : List Variable) :
    portSolveWithS r vs k p hv avoid = portSolveWith r vs k p hv avoid := by
  unfold portSolveWithS portSolveWith
  have e := unifyS_eq r k (sortsOf vs) (dagsOf r vs p)
  dsimp only
  split
  all_goals
    rename_i hl
    split <;> rename_i hr <;> rw [← e, hl] at hr <;> cases hr <;> rfl

end TamarinAlgebra.MaudeUnify

namespace TamarinAlgebra.FactoredMaudeUnify
open TotalUnifyWire MaudeUnify FactoredUnification FreeFactoring MaudeUnifyExport

section Factor
variable {s : Signature} [DecidableEq s.Atom] [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym]

omit [DecidableEq s.Atom] [DecidableEq s.FreeSym] [DecidableEq s.CSym] [DecidableEq s.ACSym] in
private theorem substitute_append (p q : Problem s) (σ : Substitution s) :
    (p ++ q).substitute σ = p.substitute σ ++ q.substitute σ := by
  simp only [Problem.substitute, List.map_append]

/-- Bind `v` to `t`. Unlike `FreeFactoring.bind`, delayed equations stay
delayed: a binding does not change their heads. -/
def bindKept (p : Problem s) (v : Variable) (t : Term s) (rest kept : Problem s)
    (θ : Substitution s) (ok : HasSort t v.sort ∧ ¬ t.Occurs v)
    (tr : Trace p .identity (⟨.var v,t⟩ :: (rest ++ kept)) θ) : Frame p :=
  ⟨rewrite v t rest, rewrite v t kept, (Substitution.binding v t ok.1).compose θ,
    by rw [rewrite_eq v t ok.1, rewrite_eq v t ok.1, ← substitute_append]
       exact tr.trans (.bind v t ok.1 ok.2 _ _)⟩

/-- Delay the equation `a = b` behind the equations delayed before it. -/
def delay (p : Problem s) (a b : Term s) (rest kept : Problem s) (θ : Substitution s)
    (tr : Trace p .identity (⟨a,b⟩ :: (rest ++ kept)) θ) : Frame p :=
  ⟨rest, kept ++ [⟨a,b⟩], θ, tr.trans (.perm (by
    rw [← List.append_assoc]
    exact (List.perm_append_singleton _ _).symm) _)⟩

/-- Bind `v` to `t` where that is sound, else delay. -/
def bindOr (p : Problem s) (v : Variable) (t : Term s) (a b : Term s) (rest kept : Problem s)
    (θ : Substitution s) (tr : Trace p .identity (⟨a,b⟩ :: (rest ++ kept)) θ)
    (oriented : Trace p .identity (⟨.var v,t⟩ :: (rest ++ kept)) θ) : Frame p :=
  match bindable v t with
  | some ok => bindKept p v t rest kept θ ok.down oriented
  | none => delay p a b rest kept θ tr

/-- One equation `a = b` of the free unifier, the bindings so far applied:
`order` is the backend's order of variables. -/
def advance (order : Variable → Nat) (p : Problem s) (a b : Term s) (rest kept : Problem s)
    (θ : Substitution s) (tr : Trace p .identity (⟨a,b⟩ :: (rest ++ kept)) θ) : Frame p :=
  match a, b, tr with
  | .var v, .var w, tr =>
    if same : v = w then ⟨rest, kept, θ, tr.trans (.discard (same ▸ .refl _) _ _)⟩
    else if v.sort = w.sort then
      -- The later variable in the backend's order is bound to the earlier.
      if order v < order w then
        bindOr p w (.var v) (.var v) (.var w) rest kept θ tr (tr.trans (.swap _ _ _ _))
      else bindOr p v (.var w) (.var v) (.var w) rest kept θ tr tr
    else
      -- The variable of the larger sort is bound to the other.
      match bindable v (.var w : Term s) with
      | some ok => bindKept p v (.var w) rest kept θ ok.down tr
      | none => bindOr p w (.var v) (.var v) (.var w) rest kept θ tr (tr.trans (.swap _ _ _ _))
  | .var v, t, tr => bindOr p v t (.var v) t rest kept θ tr tr
  | t, .var v, tr => bindOr p v t t (.var v) rest kept θ tr (tr.trans (.swap _ _ _ _))
  | .atom x, .atom y, tr =>
    if same : x = y then ⟨rest, kept, θ, tr.trans (.discard (same ▸ .refl _) _ _)⟩
    else delay p (.atom x) (.atom y) rest kept θ tr
  | .free f xs, .free g ys, tr =>
    if eq : f = g then by
      subst eq
      exact ⟨Matching.children f xs ys ++ rest, kept, θ,
        by rw [List.append_assoc]; exact tr.trans (.positional f xs ys _ _)⟩
    else delay p (.free f xs) (.free g ys) rest kept θ tr
  | a, b, tr => delay p a b rest kept θ tr

/-- The free unifier on the frame's equations, in order, children first. -/
def run1 (order : Variable → Nat) (p : Problem s) : Nat → Frame p → Frame p
  | 0, st => st
  | n+1, st =>
    match st with
    | ⟨[], _, _, _⟩ => st
    | ⟨⟨a,b⟩ :: rest, kept, θ, tr⟩ => run1 order p n (advance order p a b rest kept θ tr)

/-- The free unifier of the backend on `p`, or with `skip` none: the
bindings, and in `todo ++ kept` the equations left, with them applied. -/
def factor (order : Variable → Nat) (skip : Bool) (p : Problem s) : Frame p :=
  let start : Frame p := ⟨p, [], .identity, by rw [List.append_nil]; exact .done _ _⟩
  if skip then start else run1 order p (FreeFactoring.fuel p) start

end Factor

variable {d : Dictionary}

/-- The ranks of `MaudeUnifyExport.ranks`, with the names of the variables
and the arguments of the name constants from rows 6 and 7. -/
def ranks (w : Array (Array UInt64)) (vs : List Variable) : MaudeUnify.Ranks d.sig :=
  { MaudeUnifyExport.ranks w vs with
    atomArg := fun a => word w 7 a.val.1.toNat
    name := fun j => match vs[j]? with
      | some v => word w 6 v.id
      | none => UInt64.size + j }

/-- Maude's slots of the equations left, as `MaudeUnifyExport.slotOrder`, under
these ranks. -/
def slotOrder (w : Array (Array UInt64)) (p : Problem d.sig) : List Variable :=
  let vs := varsOf p
  nub ((((dagsOf (ranks w vs) vs p).flatMap fun q => q.1.vars ++ q.2.vars).filterMap
    fun i => vs[i]?) ++ vs)

theorem mem_slotOrder (w : Array (Array UInt64)) (p : Problem d.sig) (v : Variable) :
    v ∈ slotOrder w p ↔ p.Occurs v := by
  unfold slotOrder
  simp only [mem_nub, List.mem_append]
  rw [← varsOf_occurs]
  constructor
  · rintro (h | h)
    · obtain ⟨i, _, e⟩ := List.mem_filterMap.mp h
      exact List.mem_of_getElem? e
    · exact h
  · exact .inr

/-- The backend's free unifier on the query, as rows 8 and 9 steer it. -/
def factorOf (w : Array (Array UInt64)) (p : Problem d.sig) : Frame p :=
  factor (fun v => word w 8 v.id) (word w 9 0 != 0) p

/-- The same term with the arguments of every free application stored. -/
private def force : Term d.sig → Term d.sig
  | .var v => .var v
  | .atom a => .atom a
  | .free f xs =>
    let stored := Vector.ofFn fun i => force (xs i)
    .free f fun i => stored[i]
  | .comm f a b => .comm f (force a) (force b)
  | .ac f a b => .ac f (force a) (force b)

private theorem force_eq (t : Term d.sig) : force t = t := by
  induction t with
  | var | atom => rfl
  | free f xs ih =>
    simp only [force]
    exact congrArg (Term.free f) (funext fun i => by simpa using ih i)
  | comm f a b ia ib | ac f a b ia ib => simp only [force, ia, ib]

/-- The bindings of the free unifier are a chain of compositions, whose images
substitute again at every access. These have the images of the variables of
the query computed once, and are the same bindings (`tabled_eq`). -/
def tabled (θ : Substitution d.sig) (keys : List Variable) : Substitution d.sig where
  image v := if v ∈ keys then force (θ.image v) else θ.image v
  support := θ.support
  outside v hv := by
    simp only [force_eq, ite_self]
    exact θ.outside v hv
  sorted v := by
    simp only [force_eq, ite_self]
    exact θ.sorted v

theorem tabled_eq (θ : Substitution d.sig) (keys : List Variable) : tabled θ keys = θ := by
  have build : ∀ (f : Variable → Term d.sig) (h₁ h₂), f = θ.image →
      (⟨f, θ.support, h₁, h₂⟩ : Substitution d.sig) = θ := by
    intro f h₁ h₂ e
    subst e
    rfl
  exact build _ _ _ (funext fun v => by simp only [force_eq, ite_self])

/-- Where nothing is left, the identity is the one unifier of the empty
problem, and the port is not asked. -/
theorem identity_correctIn (avoid : List Variable) :
    (Outcome.complete [(Substitution.identity : Substitution d.sig)]).CorrectIn [] avoid := by
  have none : ∀ v, ¬ Problem.Occurs ([] : Problem d.sig) v := by
    rintro v ⟨e, he, _⟩
    cases he
  refine ⟨?_, ?_, ?_⟩
  · exact (CompleteSet.mk (fun σ _ e he => by cases he)
      (fun ρ _ => ⟨_, List.mem_singleton_self _, ρ, fun v hv => absurd hv (none v)⟩) :
        CompleteSet ([] : Problem d.sig) [Substitution.identity])
  · intro σ hσ v _
    simp only [Outcome.answers, List.mem_singleton] at hσ
    rw [hσ]
    rfl
  · intro σ _ v hv
    exact absurd hv (none v)

section
variable [Interrupt]

/-- The port's answers for the equations `q` the free unifier leaves, under
the ranks of the rank words: the identity alone where none is left, `none`
where the port gives up. -/
def residual (w : Array (Array UInt64)) (fuel : Nat) (q : Problem d.sig) (avoid : List Variable) :
    Option (List (Substitution d.sig)) :=
  if q.isEmpty then some [.identity]
  else
    let vs := slotOrder w q
    portSolveWithS (ranks w vs) vs fuel q (fun v o => (mem_slotOrder w q v).mpr o) avoid

/-- The port on the equations the free unifier leaves, its answers composed
with the free unifier's bindings and written as a reply of the total unifier;
the give-up word `#[#[3]]` where the port gives up or an answer does not fit
in words. -/
def answer (w : Array (Array UInt64)) (fuel : Nat) (p : Problem d.sig) : Array (Array UInt64) :=
  let st := factorOf w p
  let θ := tabled st.θ p.variables
  match residual w fuel (st.todo ++ st.kept) p.variables with
  | some answers => (pack p (answers.map fun σ => σ.compose θ)).getD gaveUp
  | none => gaveUp

/-- The export: `#[#[0]]` for a packet that does not decode. -/
def run (decls : Array UInt64) (w : Array (Array UInt64)) (fuel : UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) : Array (Array UInt64) :=
  match input decls nodes roots with
  | some ⟨_, p⟩ => answer w fuel.toNat p
  | none => #[#[0]]

end

theorem run_malformed {decls : Array UInt64} {nodes : Array (Array UInt64)} {roots : Array UInt64}
    (h : input decls nodes roots = none) (w : Array (Array UInt64)) (fuel : UInt64) :
    run decls w fuel nodes roots = #[#[0]] := by
  simp only [run, h]

theorem residual_correctIn (w : Array (Array UInt64)) (fuel : Nat) (q : Problem d.sig)
    (avoid : List Variable) {answers} (h : residual w fuel q avoid = some answers) :
    (Outcome.complete answers).CorrectIn q avoid := by
  unfold residual at h
  split at h
  · next empty =>
    cases h
    rw [List.isEmpty_iff.mp empty]
    exact identity_correctIn avoid
  · rw [portSolveWithS_eq (s := d.sig)] at h
    obtain ⟨complete, rest⟩ := portSolveWith_spec _ _ fuel _ _
      (fun v hv => (mem_slotOrder w _ v).mp hv) _ h
    exact ⟨complete, fun σ hσ => (rest σ hσ).1, fun σ hσ => (rest σ hσ).2⟩

theorem answer_valid (w : Array (Array UInt64)) (fuel : Nat) (p : Problem d.sig) :
    answer w fuel p = gaveUp ∨
      ∃ answers, (Outcome.complete answers).CorrectIn p [] ∧
        Packet.Decodes p (answer w fuel p) answers := by
  unfold answer
  simp only [tabled_eq]
  split
  · next answers h =>
    have residual : (Outcome.complete answers).CorrectIn ((factorOf w p).todo ++ (factorOf w p).kept)
        (p.variables ++ []) := by
      rw [List.append_nil]
      exact residual_correctIn w fuel _ _ h
    have lifted := (factorOf w p).trace.correctIn (fun v hv => (p.mem_variables v).mpr hv) residual
    cases packed : pack p (answers.map fun σ => σ.compose (factorOf w p).θ) with
    | none => exact .inl rfl
    | some wire => exact .inr ⟨_, lifted, by simpa using Packet.pack_decodes p _ wire packed⟩
  · exact .inl rfl

theorem run_valid {decls : Array UInt64} {nodes : Array (Array UInt64)} {roots : Array UInt64}
    {d : Dictionary} {p : Problem d.sig} (h : input decls nodes roots = some ⟨d, p⟩)
    (w : Array (Array UInt64)) (fuel : UInt64) :
    run decls w fuel nodes roots = gaveUp ∨
      ∃ answers, (Outcome.complete answers).CorrectIn p [] ∧
        Packet.Decodes p (run decls w fuel nodes roots) answers := by
  have e : run decls w fuel nodes roots = answer w fuel.toNat p := by simp only [run, h]
  rw [e]
  exact answer_valid w fuel.toNat p

end TamarinAlgebra.FactoredMaudeUnify
