import TamarinAlgebra.Spec.Models
import TamarinAlgebra.Spec.Rewriting
import TamarinAlgebra.Spec.Wire.Packets

/-!
# Naming the variables of an answer

`UnavailableSort`: `marked k t` says that a variable or a symbol of sort `k`
occurs in `t`, and `noNatWitness p σ` that no image of a query variable holds a
variable of the sort of natural numbers. `clean_images` proves that a solution
without natural numbers is an instance only of members without them; it is
here because it uses the private model `markers`.

`UnifierNames`: the caller reads a reply of the unifier through tables that
give every variable a member adds a target, a label or a query variable
(`Tables`, `tables`, `apply`). `Decodes` reads a reply whose added variables are
numbered from a base; `Labelled`, `Fresh`, `Above` and `Unused` are the naming
conditions, `kept` the members a caller without natural numbers keeps, and
`Correct kernel` the statement of the naming export: a reply that can be read
through the tables reads as the given family up to an injective renaming of
each member, and no label of a range is the label of a query variable of its
sort.
-/

namespace TamarinAlgebra.UnavailableSort
variable {s : Signature}

private def markers (s : Signature) (k : SortId) : Model s where
  Carrier := Bool
  atom a := s.atomSort a == k
  free f args := (s.outputSort f == k) || (List.ofFn args).any id
  comm f l r := (s.cSort f == k) || l || r
  ac f l r := (s.acSort f == k) || l || r
  comm_swap := by intros; simp [Bool.or_comm,Bool.or_left_comm]
  ac_swap := by intros; simp [Bool.or_comm,Bool.or_left_comm]
  ac_assoc := by intros; simp [Bool.or_comm,Bool.or_left_comm]

def marked (k : SortId) (t : Term s) : Bool :=
  (markers s k).eval (fun v => v.sort == k) t

private theorem root_marked (t : Term s) (k : SortId) (h : t.rootSort = k) : marked k t := by
  cases t <;> simp_all [Term.rootSort,marked,markers,Model.eval]

private theorem occurrence (t : Term s) {v : Variable} (occ : t.Occurs v) (σ : Substitution s)
    (k : SortId) (h : marked k (σ.image v)) : marked k (σ.apply t) := by
  induction t with
  | var u => exact occ ▸ h
  | atom a => contradiction
  | free f args ih =>
    obtain ⟨i,hi⟩ := occ
    apply Bool.or_eq_true_iff.mpr (.inr _)
    exact List.any_eq_true.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i hi⟩
  | comm f a b ia ib | ac f a b ia ib =>
    rcases occ with h|h
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (ia h))))
    · exact Bool.or_eq_true_iff.mpr (.inr (ib h))

def noNatWitness (p : Problem s) (σ : Substitution s) := p.variables.all fun v =>
  (σ.image v).variables.all (fun w => w.sort != .nat)

/-- Substitution cannot erase an occurrence of a Nat variable modulo B.
Any instance with Nat-free observed images therefore factors through a row
with no Nat witness in any observed image. -/
theorem clean_images (vs : List Variable) (ρ σ δ : Substitution s)
    (clean : ∀ v ∈ vs, marked .nat (ρ.image v) = false)
    (agree : ∀ v ∈ vs, EquivB (ρ.image v) (δ.apply (σ.image v))) :
    vs.all (fun v => (σ.image v).variables.all (fun w => w.sort != .nat)) := by
  refine List.all_eq_true.mpr (fun v hv => List.all_eq_true.mpr (fun w hw => ?_))
  by_cases eq : w.sort = .nat
  case neg => simpa using eq
  exfalso
  have sort := Term.rootSort_le (δ.sorted w)
  rw [eq] at sort
  have nat_only {k : SortId} (h : Subsort k .nat) : k = .nat := by cases h; rfl
  have root := nat_only sort
  have got := occurrence (σ.image v) ((Term.mem_variables ..).mp hw) δ .nat (root_marked _ _ root)
  have same := (agree v hv).eval_eq (markers s .nat) (fun i => i.sort == .nat)
  change marked .nat (ρ.image v) = marked .nat (δ.apply (σ.image v)) at same
  rw [clean v hv,got] at same
  contradiction

end TamarinAlgebra.UnavailableSort

namespace TamarinAlgebra.UnifierNames
open TotalUnifyWire
variable {d : Dictionary}

/-- The caller's identifier of a name hint, and an index. -/
abbrev Label := UInt64 × UInt64

/-- The label of the variable in row `v.id` of the request: words `2 v.id`
and `2 v.id + 1` of the table. -/
def label (names : Array UInt64) (v : Variable) : Option Label := do
  return (← names[2 * v.id]?, ← names[2 * v.id + 1]?)

/-- The variable a label stands for. Its identifier is at least `base`, so
with `base` above the query it is no variable of the query, and distinct
labels or sorts give distinct variables. -/
def named (base : Nat) (l : Label) (s : SortId) : Variable :=
  ⟨base + (l.1.toNat * UInt64.size + l.2.toNat), s⟩

/-- The least identifier above the variables of the query. -/
abbrev base (p : Problem d.sig) : Nat := VariablePermutation.freshBound p.variables

def kindOfSort : SortId → UInt64
  | .pub => 5 | .fresh => 6 | .msg => 7 | .node => 8 | .nat => 9

def sortOfKind (k : UInt64) : Option SortId :=
  if k == 5 then some .pub else if k == 6 then some .fresh else if k == 7 then some .msg
  else if k == 8 then some .node else if k == 9 then some .nat else none

/-- A token of kind 5 to 9 is a labelled variable of the sort the kind
stands for, with the index as its second word and the hint as its third. No
other variable can be written. Every other token is read as in a reply of the
unifier. -/
def step (d : Dictionary) (base : Nat) (stack : List (Term d.sig)) (t : Token) :
    Option (List (Term d.sig)) :=
  match sortOfKind t.kind with
  | some s => some (.var (named base (t.arg, t.id) s) :: stack)
  | none => if t.kind == 0 then none else Packet.step d stack t

def execute (d : Dictionary) (base : Nat) (code : List Token) (stack : List (Term d.sig)) :=
  code.foldlM (step d base) stack

def readBinding (d : Dictionary) (base : Nat) (row : Array UInt64) : Option (Variable × Term d.sig) := do
  let v :: s :: words := row.toList | none
  guard (s ≤ 4)
  let [t] ← execute d base (← Packet.tokenize words) [] | none
  return (⟨v.toNat, sortOf s⟩, t)

/-- An arm is a separator and then one row for each query variable it binds,
in the order of the query. A variable without a row is left alone. -/
inductive Payload (d : Dictionary) (base : Nat) (vs : List Variable) :
    List (Array UInt64) → List (Substitution d.sig) → Prop where
  | nil : Payload d base vs [] []
  | cons {bindings rest images σ answers} :
      bindings.mapM (readBinding d base) = some images →
      (images.map Prod.fst).Sublist vs →
      (∀ v ∈ vs, σ.image v = (images.lookup v).getD (.var v)) →
      Payload d base vs rest answers → Payload d base vs (#[] :: bindings ++ rest) (σ :: answers)

def Decodes (p : Problem d.sig) (wire : Array (Array UInt64)) (answers : List (Substitution d.sig)) :=
  ∃ rows, wire.toList = #[1] :: rows ∧ Payload d (base p) p.variables.eraseDups rows answers

/-- Every query variable has a label, and two of one sort have different ones. -/
structure Labelled (names : Array UInt64) (p : Problem d.sig) : Prop where
  total : ∀ v, p.Occurs v → (label names v).isSome
  distinct : ∀ u v, p.Occurs u → p.Occurs v → u.sort = v.sort → label names u = label names v → u = v

/-- The answer leaves a query variable alone or sends it to a term whose
variables are labelled, with labels that no query variable of their sort has. -/
def Fresh (names : Array UInt64) (p : Problem d.sig) (σ : Substitution d.sig) : Prop :=
  ∀ v, p.Occurs v → σ.image v = .var v ∨
    ∀ w, (σ.image v).Occurs w → ∃ l, w = named (base p) l w.sort ∧
      ∀ u, p.Occurs u → u.sort = w.sort → label names u ≠ some l

/-- Every variable of the range has the hint `0` and an index above every
index of the query. -/
def Above (names : Array UInt64) (p : Problem d.sig) (σ : Substitution d.sig) : Prop :=
  ∀ v, p.Occurs v → ∀ w, (σ.image v).Occurs w → ∃ i : UInt64, w = named (base p) (0, i) w.sort ∧
    ∀ u l, p.Occurs u → label names u = some l → l.2 < i

/-- Every variable of the range has the hint `0` and an index that no
variable of the query has. -/
def Unused (names : Array UInt64) (p : Problem d.sig) (σ : Substitution d.sig) : Prop :=
  ∀ v, p.Occurs v → ∀ w, (σ.image v).Occurs w → ∃ i : UInt64, w = named (base p) (0, i) w.sort ∧
    ∀ u l, p.Occurs u → label names u = some l → l.2 ≠ i

/-- The answers the caller keeps: all of them, or those without a variable of
the sort of natural numbers when its module has no such sort. -/
def kept (nat : Bool) (p : Problem d.sig) (answers : List (Substitution d.sig)) :=
  if nat then answers else answers.filter (UnavailableSort.noNatWitness p)

/-- What a range variable becomes: a labelled variable, or the query variable
in the given row of the arm, which is bound to it alone. -/
inductive Target where
  | name (l : Label)
  | self (row : Nat)
  deriving DecidableEq

structure Entry where
  source : Variable
  target : Target

/-- Five words for each range variable: its identifier and sort, then `0`
with the hint and the index of its label, or `1` with the row of a query
variable. -/
def entries : List UInt64 → Option (List Entry)
  | id :: sort :: kind :: a :: b :: rest =>
    if sort ≤ 4 then
      (entries rest).bind fun es =>
        if kind == 0 then some (⟨⟨id.toNat, sortOf sort⟩, .name (a, b)⟩ :: es)
        else if kind == 1 then some (⟨⟨id.toNat, sortOf sort⟩, .self a.toNat⟩ :: es)
        else none
    else none
  | [] => some []
  | _ => none

/-- The tables of a family: the identifier and sort words of the query
variables, in the order of the rows of every arm, and for each arm that is
kept its position in the reply and its entries. -/
structure Tables where
  heads : List UInt64
  arms : List (Nat × List Entry)

def tables (words : Array (Array UInt64)) : Option Tables :=
  match words.toList with
  | status :: heads :: rows =>
    if status = #[1] then
      (rows.mapM fun (row : Array UInt64) => match row.toList with
        | arm :: rest => (entries rest).map fun es => (arm.toNat, es)
        | [] => none).map fun arms => ⟨heads.toList, arms⟩
    else none
  | _ => none

def find (es : List Entry) (w : Variable) : Option Target :=
  (es.find? fun e => e.source == w).map (·.target)

def tokenVariable (t : Token) : Option Variable :=
  if t.kind == 0 then some ⟨t.id.toNat, sortOf t.arg⟩ else none

/-- The token of a variable becomes the token of its label. -/
def renameToken (es : List Entry) (t : Token) : Option Token :=
  match tokenVariable t with
  | some w =>
    match find es w with
    | some (.name l) => some ⟨kindOfSort w.sort, l.2, l.1⟩
    | _ => none
  | none => some t

/-- A binding row of a reply of the unifier, with its image left in tokens. -/
structure Row where
  key : UInt64
  sort : UInt64
  code : List Token

def Row.variables (r : Row) : List Variable := r.code.filterMap tokenVariable

def parseRow (row : Array UInt64) : Option Row :=
  match row.toList with
  | key :: sort :: words => (Packet.tokenize words).map fun code => ⟨key, sort, code⟩
  | _ => none

/-- An empty row closes the rows gathered after it into an arm. -/
def collect (row : Array UInt64) (s : List (Array UInt64) × List (List (Array UInt64))) :
    List (Array UInt64) × List (List (Array UInt64)) :=
  if row.size = 0 then ([], s.1 :: s.2) else (row :: s.1, s.2)

/-- The row binds its query variable to a range variable, and nothing else,
whose target is the query variable of this row. -/
def stands (es : List Entry) (row : Nat) (r : Row) : Bool :=
  match r.code with
  | [t] =>
    match tokenVariable t with
    | some w => find es w == some (.self row)
    | none => false
  | _ => false

/-- The row with its variables renamed, or nothing for a row that binds a
query variable to the variable that takes its place. -/
def emitRow (es : List Entry) (e : Row × Nat) : Option (Option (Array UInt64)) :=
  if stands es e.2 e.1 then some none
  else (e.1.code.mapM (renameToken es)).map fun (code : List Token) =>
    some (e.1.key :: e.1.sort :: code.flatMap Token.words).toArray

def emitArm (es : List Entry) (arm : List Row) : Option (List (Array UInt64)) :=
  (arm.zipIdx.mapM (emitRow es)).map fun rows => #[] :: rows.filterMap id

/-- No variable of the arm has the sort of natural numbers. -/
def natFree (arm : List Row) : Bool :=
  arm.all fun r => r.variables.all fun w => w.sort != .nat

/-- The arms with a table, in order. An arm without one must have a variable
of the sort of natural numbers, and the caller's module must lack that sort. -/
def select (nat : Bool) : List (List Row × Nat) → List (Nat × List Entry) →
    Option (List (List (Array UInt64)))
  | [], [] => some []
  | [], _ :: _ => none
  | arm :: arms, [] => if !nat && !natFree arm.1 then select nat arms [] else none
  | arm :: arms, t :: ts =>
    if t.1 = arm.2 then (emitArm t.2 arm.1).bind fun out => (select nat arms ts).map (out :: ·)
    else if !nat && !natFree arm.1 then select nat arms (t :: ts) else none

/-- The reply of the unifier read through the tables: the status row and, for
each arm with a table, a separator and the rows the table leaves. Every arm
must list the query variables as the tables do. -/
def apply (words : Array (Array UInt64)) (nat : Bool) (reply : Array (Array UInt64)) :
    Option (Array (Array UInt64)) :=
  (tables words).bind fun t =>
    let state := reply.foldr collect ([], [])
    if state.1 = [#[1]] then
      (state.2.mapM fun (rows : List (Array UInt64)) => rows.mapM parseRow).bind fun arms =>
        if arms.all (fun arm => (arm.flatMap fun r => [r.key, r.sort]) = t.heads) then
          (select nat arms.zipIdx t.arms).map fun out => (#[1] :: out.flatten).toArray
        else none
    else none

/-- The procedure takes the labels of the query variables, their identifier
and sort words, the range variables of each arm as identifier and sort words,
a proposal, whether the caller's module has natural numbers, and whether the
caller settles for indices the query does not use where none are left above
its indices. -/
abbrev Kernel := Array UInt64 → Array UInt64 → Array (Array UInt64) → Array (Array UInt64) → Bool →
  Bool → Array (Array UInt64)

/-- One sort-preserving injection renames all variables in the observed
images of this member. Identity bindings are observed too. -/
def RangeRenaming (p : Problem d.sig) (σ τ : Substitution d.sig) : Prop :=
  let sources := p.variables.flatMap fun v => (σ.image v).variables
  ∃ rename : Variable → Variable,
    (∀ w ∈ sources, (rename w).sort = w.sort) ∧
    (∀ u ∈ sources, ∀ v ∈ sources, rename u = rename v → u = v) ∧
    ∀ v ∈ p.variables, τ.image v = (σ.image v).subst (fun w => .var (rename w))

/-- What a reading through the tables of the procedure means, for a reply
that decodes to a family of answers of a request of the unifier. The
procedure does not see the reply, and nothing is assumed about what it is
told of it. -/
structure Correct (kernel : Kernel) : Prop where
  valid : ∀ ds ns es names heads ranges proposal nat low reply d p raw named,
    input ds ns es = some ⟨d, p⟩ → Packet.Decodes p reply raw →
    apply (kernel names heads ranges proposal nat low) nat reply = some named →
    ∃ answers, Decodes p named answers ∧
      (answers ≠ [] → Labelled names p) ∧
      OutputRefinement ⟨p, []⟩ (kept nat p raw) answers ∧
      Rewriting.Aligned (RangeRenaming p) (kept nat p raw) answers ∧
      (∀ σ ∈ answers, Fresh names p σ) ∧
      (proposal = #[] → ∀ σ ∈ answers, Unused names p σ) ∧
      (proposal = #[] → low = false → ∀ σ ∈ answers, Above names p σ)

end TamarinAlgebra.UnifierNames
