import Tamarin.TotalUnifyPacket
import Tamarin.ReferenceMatching
import Tamarin.MaudeOperations
import Tamarin.SortCheck

/-!
# Checking a proposed family of unifiers

A caller proposes a family `C` of unifiers of a query, for instance the
family Maude prints, in Maude's order and with Maude's names. The family is
accepted only when it is a complete set of unifiers, and this module proves
that it then is (`run_accepted`). The check:

* reads every member from its rows, the reply format of
  `tamarin_theory_maude_unify` without the status row: an empty row, then one
  binding row per variable of the query (`Packet.readBinding`), all members in
  one order `vs` of the query's variables, without repetition;
* reads a member as the substitution that sends each variable of `vs` to the
  term of its row and every other variable to itself (`member`). Nothing is
  assumed about the terms: a variable may be bound to itself or to a term with
  variables of the query, and a variable of a range may have the identity of a
  variable of the query; it then is that variable. The substitution is applied
  simultaneously, not chased, and need not be idempotent;
* checks that every term has a sort at or below the sort of its variable
  (`Term.checkSort`) and that every member makes the two sides of every
  equation equal modulo the axioms (`ReferenceMatching.equal`): `C` is sound;
* lists the complete family `P` of the total unifier (`TotalUnifyWire.family`,
  the family `tamarin_theory_unify` replies, in its order) and checks that each
  member `π` of `P` is an instance of some member `c` of `C` on the variables of
  the query: the matcher finds `θ` with `θ(c(x)) = π(x)` modulo the axioms for
  every `x` of `vs`, every variable of the images of `c` bindable and the
  variables of `π` rigid. The matcher never instantiates its subject, so no
  renaming apart is needed: a variable that occurs in `c` and in `π` is bindable
  on the side of `c` only, and this is exactly the instance relation
  (`Substitution.InstanceOn`), in which only the general side is instantiated.

Then every unifier is an instance of a member of `P` and so of a member of `C`
(`Substitution.instanceOn_trans`). `C` need not be a reordering or a renaming
of `P`: neither is minimal.

The hints only order the search: for the member of index `j` of `P`, the member
of `C` of index `hints[j]` is tried first, then every member in order.

Replies: `#[#[1]]` accepted; `#[#[2, reason, index]]` refused, with the reasons
`1` (the rows of the member of that index do not name the query's variables in
the order of member 0, or those of member 0 do not name each of them once),
`2` (a term of that member has no sort at or below its variable's sort), `3`
(that member does not solve every equation), `4` (the member of that index of
`P` is an instance of no member); `#[#[0]]` when the query or the rows do not
decode. A refusal carries no guarantee. The check never gives up.
-/
namespace Tamarin.UnifyFamilyCheck
open TotalUnifyWire

variable {d : Dictionary}

/-! ## Reading the family -/

/-- The bindings before the first empty row, and the members after it, each
read from its rows. -/
def readRows (d : Dictionary) :
    List (Array UInt64) → Option (List (Variable × Term d.sig) × List (List (Variable × Term d.sig)))
  | [] => some ([], [])
  | r :: rest => do
    let (lead, ms) ← readRows d rest
    if r = #[] then return ([], lead :: ms)
    else return ((← Packet.readBinding d r) :: lead, ms)

/-- The members of a family: rows that begin with an empty row. -/
def readFamily (d : Dictionary) (rows : List (Array UInt64)) :
    Option (List (List (Variable × Term d.sig))) :=
  match readRows d rows with
  | some ([], ms) => some ms
  | _ => none

/-- Rows that are, member by member, an empty row followed by the binding rows
of that member. -/
inductive Members (d : Dictionary) : List (Array UInt64) → List (List (Variable × Term d.sig)) → Prop
  | nil : Members d [] []
  | cons {bs rest m ms} : bs.mapM (Packet.readBinding d) = some m → Members d rest ms →
      Members d (#[] :: bs ++ rest) (m :: ms)

theorem readRows_spec : ∀ (rows : List (Array UInt64)) {lead ms}, readRows d rows = some (lead, ms) →
    ∃ lr rr, rows = lr ++ rr ∧ lr.mapM (Packet.readBinding d) = some lead ∧ Members d rr ms
  | [], lead, ms, h => by
    simp only [readRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, .nil⟩
  | r :: rest, lead, ms, h => by
    simp only [readRows] at h
    cases hr : readRows d rest with
    | none => simp [hr] at h
    | some pair =>
      obtain ⟨lead', ms'⟩ := pair
      obtain ⟨lr, rr, hrows, hlead, hms⟩ := readRows_spec rest hr
      simp only [hr, Option.bind_eq_bind, Option.bind_some] at h
      by_cases empty : r = #[]
      · simp only [empty, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], #[] :: lr ++ rr, by simp [empty, hrows], rfl, .cons hlead hms⟩
      · simp only [empty, ite_false] at h
        cases hb : Packet.readBinding d r with
        | none => simp [hb] at h
        | some b =>
          simp only [hb, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨r :: lr, rr, by simp [hrows], by simp [hb, hlead], hms⟩

theorem readFamily_spec {rows : List (Array UInt64)} {ms} (h : readFamily d rows = some ms) :
    Members d rows ms := by
  unfold readFamily at h
  split at h
  · next lead hr =>
    cases h
    obtain ⟨lr, rr, hrows, hlead, hms⟩ := readRows_spec rows hr
    cases lr with
    | nil => simpa [hrows] using hms
    | cons x xs =>
      cases hx : Packet.readBinding d x with
      | none => simp [hx] at hlead
      | some _ =>
        cases ht : xs.mapM (Packet.readBinding d) <;> simp [hx, ht] at hlead
  · cases h

/-! ## A member as a substitution -/

/-- The term of the first binding of a variable. -/
def lookup (v : Variable) : List (Variable × Term d.sig) → Option (Term d.sig)
  | [] => none
  | (w, t) :: rest => if w = v then some t else lookup v rest

theorem lookup_mem {v : Variable} {t : Term d.sig} :
    ∀ {m : List (Variable × Term d.sig)}, lookup v m = some t → (v, t) ∈ m
  | [], h => by simp [lookup] at h
  | (w, u) :: rest, h => by
    simp only [lookup] at h
    split at h
    · next e => cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_none {v : Variable} :
    ∀ {m : List (Variable × Term d.sig)}, v ∉ m.map Prod.fst → lookup v m = none
  | [], _ => rfl
  | (w, u) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookup, Ne.symm h.1, ite_false]
    exact lookup_none h.2

theorem lookup_self : ∀ {m : List (Variable × Term d.sig)}, (m.map Prod.fst).Nodup →
    ∀ b ∈ m, lookup b.1 m = some b.2
  | [], _, b, hb => by cases hb
  | (w, u) :: rest, nodup, b, hb => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [lookup]
    · have ne : w ≠ b.1 := fun e => nodup.1 (e ▸ List.mem_map_of_mem hb)
      simp only [lookup, ne, ite_false]
      exact lookup_self nodup.2 b hb

/-- A binding whose term has a sort at or below its variable's sort. -/
def sorted (b : Variable × Term d.sig) : Bool := b.2.checkSort b.1.sort

/-- The image of a variable under a member: the term of its binding, or the
variable itself. A term of the wrong sort is read as the variable, so that
every member is a substitution; the check refuses such a member. -/
def image (m : List (Variable × Term d.sig)) (v : Variable) : Term d.sig :=
  match lookup v m with
  | some t => if t.checkSort v.sort then t else .var v
  | none => .var v

/-- The substitution a member denotes. -/
def member (m : List (Variable × Term d.sig)) : Substitution d.sig where
  image := image m
  support := m.map Prod.fst
  outside v h := by simp [image, lookup_none h]
  sorted v := by
    unfold image
    split
    · split
      · next h => exact Term.checkSort_sound _ _ h
      · exact .var v
    · exact .var v

theorem member_image {m : List (Variable × Term d.sig)} (nodup : (m.map Prod.fst).Nodup)
    (ok : m.all sorted = true) : ∀ b ∈ m, (member m).image b.1 = b.2 := by
  intro b hb
  have hs : b.2.checkSort b.1.sort = true := List.all_eq_true.mp ok b hb
  change image m b.1 = b.2
  simp [image, lookup_self nodup b hb, hs]

theorem member_bindings {m : List (Variable × Term d.sig)} (nodup : (m.map Prod.fst).Nodup)
    (ok : m.all sorted = true) :
    m = (m.map Prod.fst).map fun v => (v, (member m).image v) := by
  rw [List.map_map]
  conv => lhs; rw [← List.map_id m]
  apply List.map_congr_left
  intro b hb
  simp [member_image nodup ok b hb]

/-! ## The checks -/

/-- The shared order of the variables: that of member 0. -/
def order (p : Problem d.sig) : List (List (Variable × Term d.sig)) → List Variable
  | [] => p.variables.eraseDups
  | m :: _ => m.map Prod.fst

/-- Each variable of the query exactly once. -/
def goodOrder (p : Problem d.sig) (vs : List Variable) : Bool :=
  decide vs.Nodup && vs.all (fun v => p.variables.contains v) &&
    p.variables.all (fun v => vs.contains v)

theorem goodOrder_spec {p : Problem d.sig} {vs : List Variable} (h : goodOrder p vs = true) :
    vs.Nodup ∧ ∀ v, v ∈ vs ↔ p.Occurs v := by
  simp only [goodOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, Problem.mem_variables] at h
  exact ⟨h.1.1, fun v => ⟨h.1.2 v, h.2 v⟩⟩

/-- The member solves every equation modulo the axioms. -/
def solves (p : Problem d.sig) (σ : Substitution d.sig) : Bool :=
  p.all fun e => ReferenceMatching.equal (σ.apply e.lhs) (σ.apply e.rhs)

theorem solves_spec {p : Problem d.sig} {σ : Substitution d.sig} (h : solves p σ = true) : p.Solves σ :=
  fun e he => (ReferenceMatching.equal_iff (s := d.sig) _ _).mp (List.all_eq_true.mp h e he)

/-- The equations `c(x) = π(x)` for the variables `x` of `vs`, `c(x)` the pattern. -/
def matchProblem (vs : List Variable) (c π : Substitution d.sig) : Problem d.sig :=
  vs.map fun x => ⟨c.image x, π.image x⟩

variable [Interrupt]

/-- The first member that fails a check, with the reason. -/
def badMember (p : Problem d.sig) (vs : List Variable) :
    Nat → List (List (Variable × Term d.sig)) → Option (UInt64 × Nat)
  | _, [] => none
  | i, m :: rest => Interrupt.guard none fun _ =>
    if m.map Prod.fst ≠ vs then some (1, i)
    else if !(m.all sorted) then some (2, i)
    else if !(solves p (member m)) then some (3, i)
    else badMember p vs (i + 1) rest

theorem badMember_none {p : Problem d.sig} {vs : List Variable} :
    ∀ {i ms}, badMember p vs i ms = none →
      ∀ m ∈ ms, m.map Prod.fst = vs ∧ m.all sorted = true ∧ solves p (member m) = true
  | _, [], _ => by simp
  | i, m :: rest, h => by
    simp only [badMember, Interrupt.guard] at h
    split at h
    · cases h
    · next shape =>
      split at h
      · cases h
      · next sorts =>
        split at h
        · cases h
        · next sol =>
          intro m' hm'
          rcases List.mem_cons.mp hm' with rfl | hm'
          · simp only [Decidable.not_not] at shape
            simp only [Bool.not_eq_true', Bool.not_eq_false] at sorts sol
            exact ⟨shape, sorts, sol⟩
          · exact badMember_none h m' hm'

/-- `π` is an instance of `c` on `vs`: the matcher finds `θ` with
`θ(c(x)) = π(x)`, every variable of the images of `c` bindable. -/
def instanceOf (vs : List Variable) (c π : Substitution d.sig) : Bool :=
  let q := matchProblem vs c π
  (ReferenceMatching.first q (MaudeOperations.patternVariables q)).isSome

theorem instanceOf_sound {p : Problem d.sig} {vs : List Variable}
    (hvs : ∀ v, v ∈ vs ↔ p.Occurs v) {c π : Substitution d.sig}
    (h : instanceOf vs c π = true) : Substitution.InstanceOn p.Occurs π c := by
  let q := matchProblem vs c π
  obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.mp h
  have head := ReferenceMatching.first_eq q (MaudeOperations.patternVariables q)
  rw [hθ] at head
  have mem : θ ∈ ReferenceMatching.solve q (MaudeOperations.patternVariables q) :=
    List.mem_of_mem_head? head.symm
  have ok := ((ReferenceMatching.matcher d.sig).correct q trivial
    (MaudeOperations.patternVariables q)).sound θ mem
  refine ⟨θ, fun v hv => ?_⟩
  have he : (⟨c.image v, π.image v⟩ : Equation d.sig) ∈ q :=
    List.mem_map.mpr ⟨v, (hvs v).mpr hv, rfl⟩
  exact (ok.1 _ he).symm

/-- `π` is an instance of the hinted member or of some member. -/
def covered (vs : List Variable) (cs : List (Substitution d.sig)) (hint : Option UInt64)
    (π : Substitution d.sig) : Bool :=
  (match hint.bind fun k => cs[k.toNat]? with
    | some c => instanceOf vs c π
    | none => false) || cs.any fun c => instanceOf vs c π

theorem covered_sound {p : Problem d.sig} {vs : List Variable}
    (hvs : ∀ v, v ∈ vs ↔ p.Occurs v) {cs : List (Substitution d.sig)} {hint π}
    (h : covered vs cs hint π = true) : ∃ c ∈ cs, Substitution.InstanceOn p.Occurs π c := by
  unfold covered at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · next c hc =>
      obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp hc
      exact ⟨c, List.mem_of_getElem? hk, instanceOf_sound hvs h⟩
    · cases h
  · obtain ⟨c, hc, hi⟩ := List.any_eq_true.mp h
    exact ⟨c, hc, instanceOf_sound hvs hi⟩

/-- The index of the first member of `P` that is an instance of no member. -/
def uncovered (vs : List Variable) (cs : List (Substitution d.sig)) (hints : Array UInt64) :
    Nat → List (Substitution d.sig) → Option Nat
  | _, [] => none
  | j, π :: rest => Interrupt.guard none fun _ =>
    if covered vs cs hints[j]? π then uncovered vs cs hints (j + 1) rest else some j

theorem uncovered_none {p : Problem d.sig} {vs : List Variable}
    (hvs : ∀ v, v ∈ vs ↔ p.Occurs v) {cs : List (Substitution d.sig)} {hints : Array UInt64} :
    ∀ {j ps}, uncovered vs cs hints j ps = none →
      ∀ π ∈ ps, ∃ c ∈ cs, Substitution.InstanceOn p.Occurs π c
  | _, [], _ => by simp
  | j, π :: rest, h => by
    simp only [uncovered, Interrupt.guard] at h
    split at h
    · next hit =>
      intro π' hπ'
      rcases List.mem_cons.mp hπ' with rfl | hπ'
      · exact covered_sound hvs hit
      · exact uncovered_none hvs h π' hπ'
    · cases h

/-- A refusal: the reason and the index of the member. -/
def refuse (reason : UInt64) (index : Nat) : Array (Array UInt64) := #[#[2, reason, index.toUInt64]]

/-- The check of the family of rows `rows` for the decoded query `p`. -/
def check (p : Problem d.sig) (rows : Array (Array UInt64)) (hints : Array UInt64) :
    Array (Array UInt64) :=
  match readFamily d rows.toList with
  | none => #[#[0]]
  | some ms =>
    let vs := order p ms
    if !(goodOrder p vs) then refuse 1 0
    else match badMember p vs 0 ms with
      | some (reason, index) => refuse reason index
      | none =>
        match uncovered vs (ms.map member) hints 0 (TotalUnifyWire.family p) with
        | some index => refuse 4 index
        | none => #[#[1]]

/-- The export on a query packet: `#[#[0]]` for one that does not decode. -/
def run (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64)
    (rows : Array (Array UInt64)) (hints : Array UInt64) : Array (Array UInt64) :=
  match input decls nodes roots with
  | none => #[#[0]]
  | some ⟨_, p⟩ => check p rows hints

/-! ## What a reply means -/

omit [Interrupt] in
theorem payload {vs : List Variable} :
    ∀ {rows : List (Array UInt64)} {ms : List (List (Variable × Term d.sig))}, Members d rows ms →
      (∀ m ∈ ms, m.map Prod.fst = vs ∧ m.all sorted = true) → vs.Nodup →
      Packet.Payload d vs rows (ms.map member)
  | _, _, .nil, _, _ => .nil
  | _, _, .cons (m := m) hb rest, ok, nodup => by
    obtain ⟨shape, sorts⟩ := ok m List.mem_cons_self
    refine .cons ?_ (payload rest (fun m' hm' => ok m' (List.mem_cons_of_mem _ hm')) nodup)
    rw [hb, ← shape]
    exact congrArg some (member_bindings (shape ▸ nodup) sorts)

theorem check_accepted {p : Problem d.sig} {rows : Array (Array UInt64)}
    {hints : Array UInt64} (h : check p rows hints = #[#[1]]) :
    ∃ answers vs, vs.Nodup ∧ (∀ v, v ∈ vs ↔ p.Occurs v) ∧
      Packet.Payload d vs rows.toList answers ∧ (Outcome.complete answers).CorrectIn p [] := by
  unfold check at h
  split at h
  · cases h
  · next ms hms =>
    simp only at h
    split at h
    · cases h
    · next good =>
      obtain ⟨nodup, hvs⟩ := goodOrder_spec (by simpa using good)
      split at h
      · cases h
      · next bad =>
        split at h
        · cases h
        · next none_ =>
          have each := badMember_none bad
          have cover := uncovered_none hvs none_
          refine ⟨ms.map member, order p ms, nodup, hvs,
            payload (readFamily_spec hms) (fun m hm => ⟨(each m hm).1, (each m hm).2.1⟩) nodup, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_⟩
            · intro σ hσ
              obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hσ
              exact solves_spec (each m hm).2.2
            · intro ρ hρ
              obtain ⟨π, hπ, hρπ⟩ := (TotalUnifyWire.family_correct p).mathematical.covers ρ hρ
              obtain ⟨c, hc, hπc⟩ := cover π hπ
              exact ⟨c, hc, Substitution.instanceOn_trans _ hρπ hπc⟩
          · intro σ hσ v hv
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hσ
            apply (member m).outside
            change v ∉ m.map Prod.fst
            rw [(each m hm).1]
            exact fun mem => hv ((hvs v).mp mem)
          · intro σ _ v _ w _ _ hw
            cases hw

theorem check_status (p : Problem d.sig) (rows : Array (Array UInt64))
    (hints : Array UInt64) :
    check p rows hints = #[#[0]] ∨ check p rows hints = #[#[1]] ∨
      ∃ reason index, check p rows hints = #[#[2, reason, index]] := by
  unfold check
  split
  · exact .inl rfl
  · simp only
    split
    · exact .inr (.inr ⟨_, _, rfl⟩)
    · split
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · split
        · exact .inr (.inr ⟨_, _, rfl⟩)
        · exact .inr (.inl rfl)

theorem run_malformed {decls : Array UInt64} {nodes : Array (Array UInt64)}
    {roots : Array UInt64} (h : input decls nodes roots = none) (rows hints) :
    run decls nodes roots rows hints = #[#[0]] := by
  simp only [run, h]

theorem run_accepted {decls : Array UInt64} {nodes : Array (Array UInt64)}
    {roots : Array UInt64} {d : Dictionary} {p : Problem d.sig} (h : input decls nodes roots = some ⟨d, p⟩)
    {rows hints} (accepted : run decls nodes roots rows hints = #[#[1]]) :
    ∃ answers vs, vs.Nodup ∧ (∀ v, v ∈ vs ↔ p.Occurs v) ∧
      Packet.Payload d vs rows.toList answers ∧ (Outcome.complete answers).CorrectIn p [] := by
  simp only [run, h] at accepted
  exact check_accepted accepted

theorem run_status (decls : Array UInt64) (nodes : Array (Array UInt64))
    (roots : Array UInt64) (rows hints) :
    run decls nodes roots rows hints = #[#[0]] ∨ run decls nodes roots rows hints = #[#[1]] ∨
      ∃ reason index, run decls nodes roots rows hints = #[#[2, reason, index]] := by
  unfold run
  split
  · exact .inl rfl
  · exact check_status _ _ _

end Tamarin.UnifyFamilyCheck
