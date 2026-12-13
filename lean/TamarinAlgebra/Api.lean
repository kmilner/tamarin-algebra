import TamarinAlgebra.Spec
import TamarinAlgebra.Runtime
import TamarinAlgebra.Rewrite.Tables.CertifiedTableReport

/-!
# The typed interface

Unification, matching, certification of a theory, reduction and variants on
terms written as Lean values, without the machine words of the exports.

* `Symbol`, `Term`, `Theory`: what a user writes. A term is a variable, a name
  (a rigid constant) or an application of a symbol; a theory is a
  `TamarinAlgebra.Theory.Signature` (the equational builtins, the arities of
  the user's free symbols, the number of the user's AC symbols) and the user's
  rewrite rules, oriented left to right.
* `Theory.Sig`, `Theory.denote`: what a term means. `Theory.Sig T` is the
  signature of the specification (`Spec/Algebra.lean`) with the symbols of the
  theory and every name; `Theory.denote T t` is the term of the specification
  that `t` denotes, `none` when `t` applies a symbol the theory does not
  declare or applies it to the wrong number of arguments.
  `Theory.problem`, `Theory.equations` and `Theory.Denotes` lift that to
  equations, to the rules of the theory (its builtin rules first) and to
  substitutions.
* `unify`, `matchTerms`, `certify`, `reduce`, `variants`, `variantsCheck`:
  the operations.
  Each encodes its arguments as the packets of an export of
  `TamarinAlgebra/Runtime.lean`, calls it with a `poll` that never says stop
  when it takes one, and decodes the reply. A reply is `.answer`, `.gaveUp`
  (no claim) or `.malformed` (the input does not denote); `certify` replies
  with a `CertifyVerdict`: `.accepted`, `.rejected` or `.outOfBudget`.

What each answer means is stated in `TamarinAlgebra/Contract.lean`, section
"Typed API" (`Api.unify_correct`, `Api.matchTerms_correct`,
`Api.certify_sound`, `Api.reduce_correct`, `Api.variants_correct`,
`Api.variantsCheck_correct`; for a caller's own list of rules,
`Api.rulesAgree_canonical`), in terms
of the definitions of `Spec/` applied to the denotations of the inputs and the
outputs. `Tests/ApiExample.lean` shows them in use.
-/

namespace TamarinAlgebra.Api

/-! ## What a user writes -/

set_option deriving.decEq.linear_construction_threshold 20 in
/-- The function symbols of a theory. The builtins are those of
`Spec/Wire/Theory.lean`: Diffie–Hellman (`exp`, `inv`, `one`, `dhNeutral`, and
the AC product `mult`), exclusive or (AC `xor`, `zero`), bilinear pairing
(`pmult`, the commutative `em`), multisets (AC `union`) and natural numbers
(AC `tplus`, `tone`). `user i` is the `i`-th free symbol of the signature's
`free` list, `userAC j` its `j`-th AC symbol. A builtin is a symbol of a
theory only when its builtin is enabled. -/
inductive Symbol where
  | exp | inv | one | dhNeutral | mult
  | xor | zero
  | pmult | em
  | union
  | tplus | tone
  | user (i : Nat)
  | userAC (j : Nat)
  deriving DecidableEq, Repr

/-- A term: a variable or a name, each with an identifier and a sort, or a
symbol applied to arguments. An AC symbol takes two or more arguments, read as
a product nested to the right. -/
inductive Term where
  | var (id : Nat) (sort : SortId)
  | name (id : Nat) (sort : SortId)
  | app (symbol : Symbol) (args : List Term)
  deriving Repr

instance : Inhabited Term := ⟨.var 0 .msg⟩

mutual
/-- Syntactic equality of terms, by structural recursion, so that the kernel
evaluates it (`==` and `=` on replies under `decide +kernel`). -/
def Term.beq : Term → Term → Bool
  | .var i s, .var j t => decide (i = j) && decide (s = t)
  | .name i s, .name j t => decide (i = j) && decide (s = t)
  | .app f xs, .app g ys => decide (f = g) && Term.beqArgs xs ys
  | _, _ => false

def Term.beqArgs : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => Term.beq x y && Term.beqArgs xs ys
  | _, _ => false
end

mutual
theorem Term.beq_iff : ∀ (x y : Term), Term.beq x y = true ↔ x = y
  | .var i s, .var j t => by simp [Term.beq]
  | .name i s, .name j t => by simp [Term.beq]
  | .app f xs, .app g ys => by
    simp only [Term.beq, Bool.and_eq_true, decide_eq_true_eq, Term.beqArgs_iff xs ys, app.injEq]
  | .var _ _, .name _ _ | .var _ _, .app _ _ | .name _ _, .var _ _ | .name _ _, .app _ _
  | .app _ _, .var _ _ | .app _ _, .name _ _ => by simp [Term.beq]

theorem Term.beqArgs_iff : ∀ (xs ys : List Term), Term.beqArgs xs ys = true ↔ xs = ys
  | [], [] => by simp [Term.beqArgs]
  | x :: xs, y :: ys => by
    simp only [Term.beqArgs, Bool.and_eq_true, Term.beq_iff x y, Term.beqArgs_iff xs ys, List.cons.injEq]
  | [], _ :: _ | _ :: _, [] => by simp [Term.beqArgs]
end

instance : BEq Term := ⟨Term.beq⟩

instance : LawfulBEq Term where
  eq_of_beq h := (Term.beq_iff _ _).mp h
  rfl := (Term.beq_iff _ _).mpr rfl

instance : DecidableEq Term := fun x y => decidable_of_iff _ (Term.beq_iff x y)

/-- A theory: its signature and its user rules, each oriented left to right.
The builtin rules of the enabled builtins are added to the user rules. A rule
may not contain a name (write a constant as a nullary user symbol). -/
structure Theory where
  signature : TamarinAlgebra.Theory.Signature
  rules : List (Term × Term)

/-- A substitution as a list of bindings. A variable is sent to the term of
its first binding, and to itself when it has none. -/
abbrev Subst := List (Variable × Term)

/-- A variant: a substitution and the values of the query under it. -/
structure Variant where
  subst : Subst
  values : List Term
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The reply of an operation. `gaveUp` claims nothing; `malformed` is the
reply to an input that does not denote (see each operation). -/
inductive Reply (α : Type) where
  | answer (a : α)
  | gaveUp
  | malformed
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-! ## What a term means -/

/-- The wire code `(kind, id)` of a symbol: kind 2 free, 3 C, 4 AC, and the
fixed ids of `Spec/Wire/Theory.lean`. A user symbol must be declared. -/
def Symbol.code (S : TamarinAlgebra.Theory.Signature) : Symbol → Option (UInt64 × UInt64)
  | .exp => some (2, TamarinAlgebra.Theory.Free.exp)
  | .inv => some (2, TamarinAlgebra.Theory.Free.inv)
  | .one => some (2, TamarinAlgebra.Theory.Free.one)
  | .dhNeutral => some (2, TamarinAlgebra.Theory.Free.dhNeutral)
  | .mult => some (4, TamarinAlgebra.Theory.AC.mult)
  | .xor => some (4, TamarinAlgebra.Theory.AC.xor)
  | .zero => some (2, TamarinAlgebra.Theory.Free.zero)
  | .pmult => some (2, TamarinAlgebra.Theory.Free.pmult)
  | .em => some (3, TamarinAlgebra.Theory.C.em)
  | .union => some (4, TamarinAlgebra.Theory.AC.union)
  | .tplus => some (4, TamarinAlgebra.Theory.AC.tplus)
  | .tone => some (2, TamarinAlgebra.Theory.Free.tone)
  | .user i => if i < S.free.size then some (2, TamarinAlgebra.Theory.base + i.toUInt64) else none
  | .userAC j => if j < S.ac.toNat then some (4, TamarinAlgebra.Theory.base + j.toUInt64) else none

/-- The declarations of a signature, without names. -/
abbrev dictionary (S : TamarinAlgebra.Theory.Signature) : TotalUnifyWire.Dictionary := ⟨S.symbols, []⟩

/-- The signature of the specification for the symbols of `S`: the declared
symbols of the theory, and every name `(id, sort)` (`TableAmbient.sig`). -/
abbrev Sig (S : TamarinAlgebra.Theory.Signature) : Signature := TableAmbient.sig (dictionary S)

mutual
/-- The term of the specification a term denotes: an application is the free,
C or AC application of the declared symbol (`SessionWire.app`), and `none`
when the symbol is not declared or has the wrong number of arguments. -/
def denote (S : TamarinAlgebra.Theory.Signature) : Term → Option (TamarinAlgebra.Term (Sig S))
  | .var id s => some (.var ⟨id, s⟩)
  | .name id s => some (.atom (.inr (id, s)))
  | .app f args => do
    let (k, id) ← f.code S
    SessionWire.app (dictionary S) k id (← denoteArgs S args)

def denoteArgs (S : TamarinAlgebra.Theory.Signature) :
    List Term → Option (List (TamarinAlgebra.Term (Sig S)))
  | [] => some []
  | t :: ts => do return (← denote S t) :: (← denoteArgs S ts)
end

/-- The signature of the terms of a theory. -/
abbrev Theory.Sig (T : Theory) : Signature := Api.Sig T.signature

/-- The term a term denotes in the theory. -/
abbrev Theory.denote (T : Theory) (t : Term) : Option (TamarinAlgebra.Term T.Sig) := Api.denote T.signature t

/-- Equations as a problem of the specification (`Spec/Unification.lean`). -/
def Theory.problem (T : Theory) (eqs : List (Term × Term)) : Option (Problem T.Sig) :=
  eqs.mapM fun e => do return ⟨← T.denote e.1, ← T.denote e.2⟩

mutual
/-- Whether a name occurs in a term. -/
def Term.hasName : Term → Bool
  | .var .. => false
  | .name .. => true
  | .app _ args => Term.hasNameArgs args

def Term.hasNameArgs : List Term → Bool
  | [] => false
  | t :: ts => t.hasName || Term.hasNameArgs ts
end

/-- The rules of the theory: the rules of its enabled builtins
(`Theory.Signature.builtinEquations`), then the user's rules. `none` when a
user rule does not denote or contains a name. -/
def Theory.equations (T : Theory) : Option (Problem T.Sig) := do
  guard (T.rules.all fun e => !e.1.hasName && !e.2.hasName)
  let bs ← T.signature.builtinEquations (dictionary T.signature)
  let us ← T.problem T.rules
  return TableAmbient.liftRules bs ++ us

/-! ## The builtin rules as data

The rules `Theory.equations` puts before the user's, written as terms a user
writes, in the order, variable numbering and argument order of the library
(`Spec/Wire/Theory.lean`): `x1`, `x2`, `x3` are the variables `1`, `2`, `3` of
sort msg. The numbering and order are part of the interface
(`Api.equations_builtinRules`). -/

namespace Builtin

def x1 : Term := .var 1 .msg

def x2 : Term := .var 2 .msg

def x3 : Term := .var 3 .msg

def exp (a b : Term) : Term := .app .exp [a, b]

def inv (a : Term) : Term := .app .inv [a]

def one : Term := .app .one []

def dhNeutral : Term := .app .dhNeutral []

def mult (a b : Term) : Term := .app .mult [a, b]

def xor (a b : Term) : Term := .app .xor [a, b]

def zero : Term := .app .zero []

def pmult (a b : Term) : Term := .app .pmult [a, b]

def em (a b : Term) : Term := .app .em [a, b]

/-- Diffie–Hellman. Rules 6, 9 and 11 are marked: each is the AC extension
`mult(l, mult(y, z)) → mult(r, z)` of rule `mult(l, y) → r` (rules 7, 10 and
12), followed for rule 6 by `mult(z, one) → z`. -/
def dh : List (Term × Term × Bool) := [
  (exp x1 one, x1, false),
  (exp dhNeutral x1, dhNeutral, false),
  (exp (exp x1 x2) x3, exp x1 (mult x2 x3), false),
  (inv (inv x1), x1, false),
  (inv one, one, false),
  (inv (mult (inv x1) x2), mult x1 (inv x2), false),
  (mult x1 (mult (inv x1) x2), x2, true),
  (mult x1 (inv x1), one, false),
  (mult x1 one, x1, false),
  (mult (inv (mult x1 x2)) (mult x2 x3), mult (inv x1) x3, true),
  (mult (inv (mult x1 x2)) x2, inv x1, false),
  (mult (inv x1) (mult (inv x2) x3), mult (inv (mult x1 x2)) x3, true),
  (mult (inv x1) (inv x2), inv (mult x1 x2), false)]

/-- Exclusive or. Rule 1 is marked: the AC extension of rule 0, followed by
rule 2. -/
def xorRules : List (Term × Term × Bool) := [
  (xor x1 x1, zero, false),
  (xor x1 (xor x1 x2), x2, true),
  (xor x1 zero, x1, false)]

/-- Bilinear pairing. No rule is marked (`pmult` is free, `em` commutative). -/
def bp : List (Term × Term × Bool) := [
  (pmult x3 (pmult x2 x1), pmult (mult x3 x2) x1, false),
  (pmult one x1, x1, false),
  (em x1 (pmult x2 x3), exp (em x1 x3) x2, false)]

end Builtin

/-- The rules of the enabled builtins, `(lhs, rhs, extension)`, in the order
of `Theory.equations`. Multisets, natural numbers and user AC symbols add
none. `extension` marks an AC extension rule: each instance of its left side
rewrites, and reduces to the same instance of its right side, with the
unmarked rules alone (`Api.equations_stated_canonical`). -/
def Theory.builtinRules (T : Theory) : List (Term × Term × Bool) :=
  (if T.signature.dh then Builtin.dh else []) ++ (if T.signature.xor then Builtin.xorRules else []) ++
    (if T.signature.bp then Builtin.bp else [])

/-- The stated equations of the theory: its unmarked builtin rules, then the
user's rules. -/
def Theory.statedRules (T : Theory) : List (Term × Term) :=
  ((T.builtinRules.filter fun r => !r.2.2).map fun r => (r.1, r.2.1)) ++ T.rules

/-- The term a variable is sent to. -/
def Subst.image (a : Subst) (v : Variable) : Term :=
  (a.lookup v).getD (.var v.id v.sort)

/-- `σ` is the substitution of the bindings `a`: every variable has the
denotation of its image under `a`. -/
def Theory.Denotes (T : Theory) (a : Subst) (σ : Substitution T.Sig) : Prop :=
  ∀ v, T.denote (a.image v) = some (σ.image v)

/-- `r` is the variant of the specification that `a` denotes. -/
def Theory.DenotesVariant (T : Theory) (a : Variant) (r : Rewriting.Variant T.Sig) : Prop :=
  T.Denotes a.subst r.subst ∧ a.values.mapM T.denote = some r.values

/-! ## Encoding and decoding

The operations write their terms as the node rows of `Spec/Wire/Theory.lean`
and read the replies with the decoders of `Spec/Wire/`. -/

/-- The word of a sort in a row: pub 0, fresh 1, msg 2, node 3, nat 4. -/
def sortWord : SortId → UInt64
  | .pub => 0 | .fresh => 1 | .msg => 2 | .node => 3 | .nat => 4

mutual
/-- The rows of a term appended to `rows` in postorder: its root is the last
row. A variable is `0, id, sort`, a name `1, id, sort`, an application
`kind, id, child row…`. -/
def Term.rows (S : TamarinAlgebra.Theory.Signature) : Term → Array (Array UInt64) → Array (Array UInt64)
  | .var id s, rows => rows.push #[0, id.toUInt64, sortWord s]
  | .name id s, rows => rows.push #[1, id.toUInt64, sortWord s]
  | .app f args, rows =>
    let code := (f.code S).getD (0, 0)
    let (rows, children) := Term.argRows S args rows #[]
    rows.push (#[code.1, code.2] ++ children)

/-- The rows of a list of terms, and the row of each one's root. -/
def Term.argRows (S : TamarinAlgebra.Theory.Signature) :
    List Term → Array (Array UInt64) → Array UInt64 → Array (Array UInt64) × Array UInt64
  | [], rows, roots => (rows, roots)
  | t :: ts, rows, roots =>
    let rows := t.rows S rows
    Term.argRows S ts rows (roots.push (rows.size - 1).toUInt64)
end

mutual
/-- Every identifier of a variable or a name fits in a word. -/
def Term.fits : Term → Bool
  | .var id _ | .name id _ => decide (id < UInt64.size)
  | .app _ args => Term.fitsArgs args

def Term.fitsArgs : List Term → Bool
  | [] => true
  | t :: ts => t.fits && Term.fitsArgs ts
end

/-- The rows and the roots of a list of terms. -/
def encode (S : TamarinAlgebra.Theory.Signature) (ts : List Term) : Array (Array UInt64) × Array UInt64 :=
  Term.argRows S ts #[] #[]

/-- Whether the rows of `ts` can be written: every identifier fits in a word
and there are fewer than `2^64` rows. -/
def encodable (S : TamarinAlgebra.Theory.Signature) (ts : List Term) : Bool :=
  Term.fitsArgs ts && decide ((encode S ts).1.size < UInt64.size)

/-- The two sides of each equation, in order. -/
def sides (eqs : List (Term × Term)) : List Term := eqs.flatMap fun e => [e.1, e.2]

/-- The symbol of a wire code, the inverse of `Symbol.code` on declared symbols. -/
def Symbol.ofCode (k id : UInt64) : Symbol :=
  if k == 3 then .em
  else if k == 4 then
    if id == TamarinAlgebra.Theory.AC.mult then .mult
    else if id == TamarinAlgebra.Theory.AC.xor then .xor
    else if id == TamarinAlgebra.Theory.AC.union then .union
    else if id == TamarinAlgebra.Theory.AC.tplus then .tplus
    else .userAC (id.toNat - 16)
  else
    if id == TamarinAlgebra.Theory.Free.exp then .exp
    else if id == TamarinAlgebra.Theory.Free.inv then .inv
    else if id == TamarinAlgebra.Theory.Free.one then .one
    else if id == TamarinAlgebra.Theory.Free.dhNeutral then .dhNeutral
    else if id == TamarinAlgebra.Theory.Free.zero then .zero
    else if id == TamarinAlgebra.Theory.Free.pmult then .pmult
    else if id == TamarinAlgebra.Theory.Free.tone then .tone
    else .user (id.toNat - 16)

/-- A term of the specification as a term a user writes: a table name `(id,
sort)` and an ambient name are the name with that identifier and sort. -/
def readback {d : TotalUnifyWire.Dictionary} : TamarinAlgebra.Term (TableAmbient.sig d) → Term
  | .var v => .var v.id v.sort
  | .atom (.inl a) => .name a.val.1.toNat a.val.2
  | .atom (.inr a) => .name a.1 a.2
  | .free (.inl f) args => .app (Symbol.ofCode 2 f.val) (List.ofFn fun i => readback (args i))
  | .free (.inr f) _ => nomatch f
  | .comm (.inl f) a b => .app (Symbol.ofCode 3 f.val) [readback a, readback b]
  | .comm (.inr f) _ _ => nomatch f
  | .ac (.inl f) a b => .app (Symbol.ofCode 4 f.val) [readback a, readback b]
  | .ac (.inr f) _ _ => nomatch f

/-- The members of a reply of the unifier or the matcher after its status
row: for each, an empty row, then one binding row for each of the `n`
variables of the query (`TotalUnifyWire.Packet.Payload`). -/
def readArms (d : TotalUnifyWire.Dictionary) (n : Nat) :
    List (Array UInt64) → Option (List (List (Variable × TamarinAlgebra.Term d.sig)))
  | [] => some []
  | r :: rest =>
    if r.isEmpty then do
      let bs ← (rest.take n).mapM (TotalUnifyWire.Packet.readBinding d)
      return bs :: (← readArms d n (rest.drop n))
    else none
termination_by rows => rows.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The family of a reply of the unifier or the matcher on the decoded query
`p`, as bindings. -/
def readFamily {d : TotalUnifyWire.Dictionary} (p : Problem d.sig) (reply : Array (Array UInt64)) :
    Option (List Subst) :=
  match reply.toList with
  | header :: rows =>
    if header == #[1] then
      (readArms d p.variables.eraseDups.length rows).map
        (·.map (·.map fun b => (b.1, readback (TableAmbient.liftTerm b.2))))
    else none
  | [] => none

/-- The term of a reply of the reducer (`SessionWire.Decodes`). -/
def readTerm (d : TotalUnifyWire.Dictionary) (reply : Array (Array UInt64)) :
    Option (TamarinAlgebra.Term (TableAmbient.sig d)) :=
  match reply.toList with
  | [status, words] =>
    if status == #[1] then do
      let code ← TotalUnifyWire.Packet.tokenize words.toList
      let [u] ← SessionWire.execute d code [] | none
      return u
    else none
  | _ => none

/-- A natural number as a word, `2^64 - 1` when it does not fit. -/
def clamp (n : Nat) : UInt64 := if n < UInt64.size then n.toUInt64 else UInt64.ofNat (UInt64.size - 1)

/-- The table of a theory: its signature and the rows of its user rules. -/
def Theory.table (T : Theory) : TamarinAlgebra.Theory.Table :=
  { T.signature with nodes := (encode T.signature (sides T.rules)).1,
                     rules := (encode T.signature (sides T.rules)).2 }

/-- The theory is well formed: its signature is valid and its rules denote. -/
def Theory.wellFormed (T : Theory) : Bool := T.signature.valid && T.equations.isSome

/-- The table of the theory can be written. -/
def Theory.encodable (T : Theory) : Bool :=
  Api.encodable T.signature (sides T.rules) && decide (T.table.packet.ns.size < UInt64.size)

/-- The rows of the terms `ts` of a call on the table of the theory can be
written after the rows of the table. -/
def Theory.callFits (T : Theory) (ts : List Term) : Bool :=
  T.encodable && Api.encodable T.signature ts &&
    decide (T.table.packet.ns.size + (encode T.signature ts).1.size < UInt64.size)

/-- A `poll` that never says stop. -/
def never : Unit → Bool := fun _ => false

/-! ## The operations -/

/-- The unifiers of a conjunction of equations modulo the axioms of the
theory's symbols (`tamarin_theory_unify`), a complete set (`Api.unify_correct`).
Its rules play no part. `.gaveUp` when the rows of the equations do not fit in
words (`encodable`), or when a member of the complete family adds more than
`2^64 - bound` variables to the equations, `bound` the least identifier above
theirs (`TotalUnifyWire.Packet.Overflows`); never on equations without a
solution that fit (`Api.unify_unsatisfiable`). `.malformed` exactly when the
signature is not valid or an equation does not denote (`Api.unify_malformed`). -/
def unify (T : Theory) (eqs : List (Term × Term)) : Reply (List Subst) :=
  let S := T.signature
  if !(S.valid && (T.problem eqs).isSome) then .malformed
  else if !encodable S (sides eqs) then .gaveUp
  else
    let e := encode S (sides eqs)
    let reply := Executable.theoryUnify never S.flags S.free S.ac e.1 e.2
    match S.query e.1 e.2 with
    | none => .gaveUp
    | some ⟨_, p⟩ =>
      match readFamily p reply with
      | some answers => .answer answers
      | none => .gaveUp

mutual
/-- The variables of a term, in order, with repetitions. -/
def Term.vars : Term → List Variable
  | .var id s => [⟨id, s⟩]
  | .name .. => []
  | .app _ args => Term.varsArgs args

def Term.varsArgs : List Term → List Variable
  | [] => []
  | t :: ts => t.vars ++ Term.varsArgs ts
end

mutual
/-- A term with each variable replaced by its image under `a`. -/
def Term.subst (a : Subst) : Term → Term
  | .var id s => a.image ⟨id, s⟩
  | .name id s => .name id s
  | .app f args => .app f (Term.substArgs a args)

def Term.substArgs (a : Subst) : List Term → List Term
  | [] => []
  | t :: ts => t.subst a :: Term.substArgs a ts
end

/-- The pattern variables the matcher may bind, as identifiers, or `none` when
two pattern variables with one identifier differ in whether they may be bound
(the matcher receives identifiers only). -/
def bindableIds (eqs : List (Term × Term)) (bindable : List Variable) : Option (Array UInt64) :=
  let pattern := (eqs.flatMap fun e => e.1.vars).eraseDups
  if pattern.all fun v => pattern.all fun w => !(w ∈ bindable && w.id == v.id) || v ∈ bindable then
    some ((pattern.filter (· ∈ bindable)).map (·.id.toUInt64)).toArray
  else none

/-- The matches of the left sides of the equations (patterns) on their right
sides (subjects) modulo the axioms of the theory's symbols, binding only the
variables of `bindable` (`tamarin_theory_match`, `Api.matchTerms_correct`). Its
rules play no part. `.gaveUp` when the rows do not fit in words, or when two
pattern variables with one identifier differ in whether they are in `bindable`
(`bindableIds`: the matcher receives identifiers); otherwise it answers
(`Api.matchTerms_answers`). `.malformed` as for `unify`. -/
def matchTerms (T : Theory) (eqs : List (Term × Term)) (bindable : List Variable) : Reply (List Subst) :=
  let S := T.signature
  if !(S.valid && (T.problem eqs).isSome) then .malformed
  else if !encodable S (sides eqs) then .gaveUp
  else
    match bindableIds eqs bindable with
    | none => .gaveUp
    | some ids =>
      let e := encode S (sides eqs)
      let reply := Executable.theoryMatch S.flags S.free S.ac e.1 e.2 ids
      match S.query e.1 e.2 with
      | none => .gaveUp
      | some ⟨_, p⟩ =>
        match readFamily p reply with
        | some answers => .answer answers
        | none => .gaveUp

mutual
/-- The symbols of a term, in order, with repetitions. -/
def Term.symbols : Term → List Symbol
  | .var .. | .name .. => []
  | .app f args => f :: Term.symbolsArgs args

def Term.symbolsArgs : List Term → List Symbol
  | [] => []
  | t :: ts => t.symbols ++ Term.symbolsArgs ts
end

/-- `p` is an instance of `r` modulo the axioms: the matcher (`matchTerms`,
patterns `r.1` and `r.2`, subjects `p.1` and `p.2`) finds one substitution of
the variables of `r` that sends both sides of `r` to those of `p` modulo B. The
variables of `p` stay as they are, also where one has the identifier of a
variable of `r`. A substitution keeps sorts: a variable of `r` of sort msg may
be sent only to a term of sort msg or a subsort (pub, fresh, nat). A variable
of sort pub requires a term of sort pub. `false` when
the matcher finds no such substitution or gives up, or when a side does not
denote. The matcher is called only when every symbol of each side of `r`
occurs in that side of `p`, which holds of every instance modulo B and
saves most calls on rules that differ. -/
def Theory.instanceOf (T : Theory) (r p : Term × Term) : Bool :=
  r.1.symbols.all (· ∈ p.1.symbols) && r.2.symbols.all (· ∈ p.2.symbols) &&
    match matchTerms T [(r.1, p.1), (r.2, p.2)] (Term.varsArgs [r.1, r.2]) with
    | .answer (_ :: _) => true
    | _ => false

/-- The rules `L` agree with the rules of the theory modulo the axioms: each
rule of `L` is an instance (`Theory.instanceOf`) of one of the rules of
`Theory.equations` (`Theory.builtinRules`, marked or not, then the user rules),
and each stated equation (`Theory.statedRules`) is an instance of a rule of
`L`. Then the table of `L` has the reductions, normal forms and replies of the
rules of the theory (`Api.rulesAgree_canonical`), so a caller can read what
`certify_sound`, `reduce_correct` and `variants_correct` say for its own list
of rules: in its own variable numbering, argument order of C and AC symbols and
association of AC products, with or without the AC extension rules, with
duplicates and with instances of rules added. A rule of `L` that is redundant
but not an instance of a rule of the theory (a consequence of the rules) is
not accepted, nor is a list that states a rule only for a narrower sort or a
more specific left side. -/
def Theory.rulesAgree (T : Theory) (L : List (Term × Term)) : Bool :=
  L.all (fun p => ((T.builtinRules.map fun r => (r.1, r.2.1)) ++ T.rules).any (T.instanceOf · p)) &&
    T.statedRules.all fun e => L.any (T.instanceOf · e)

/-- The certifier's verdict on the theory with the given budget
(`tamarin_theory_certify`).

* `.accepted`: its rules, builtin and user, are range restricted, terminating
  and confluent modulo the axioms, keep sorts, and have the finite variant
  property (`Api.certify_sound`), and every larger budget accepts the theory
  (`Api.certify_mono`).
* `.rejected`: no budget accepts the theory, and every larger budget rejects
  it (`Api.certify_rejected`, `Api.certify_rejected_mono`). It is the reply to
  a theory that is not well formed (`Theory.wellFormed`) or whose table does
  not fit in words. It does not say that the rules lack the properties above,
  only that this certifier does not show them.
* `.outOfBudget`: claims nothing. The work the budget gives ran out before the
  certifier accepted; a larger budget may accept the theory, reject it, or run
  out again.

The budget is a work counter for the checks of the rules that no builtin
component accounts for (`CertifiedTable.counter`). The certifier tries the
Diffie–Hellman presentation of the rules when they contain the DH rules, and
then the presentation without it (`CertifiedTable.strategies`). The verdict is
`.accepted` when one of them passes; otherwise `.outOfBudget` when one of them
passes every check but the row check and its row check ran out of the work
counter; otherwise `.rejected`. -/
def certify (T : Theory) (budget : Nat) : CertifyVerdict :=
  if T.wellFormed && T.encodable then
    Executable.theoryCertify T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules (clamp budget)
  else .rejected

/-- The checks of the certifier that `certifyReport` names; the constructors
of `CertifiedTableReport.Check` say what each one checks. -/
abbrev CertifyCheck := CertifiedTableReport.Check

/-- Why `certify` gives its verdict on a theory at a budget (`certifyReport`).
`rule` is the index of a user rule in `Theory.rules`, `none` when the check is
about the table as a whole or fails on a builtin rule (or a rule of a
recognised component that the theory lacks). Its verdict
(`CertifyReport.verdict`) is the verdict of `certify`
(`Api.certifyReport_verdict`). -/
inductive CertifyReport where
  /-- `certify` accepts the theory at this budget. -/
  | accepted
  /-- The theory is not well formed (`Theory.wellFormed`): the signature is not
  valid (`rule` is `none`), or the user rule `rule` contains a name or does not
  denote. `certify` rejects it. -/
  | malformed (rule : Option Nat)
  /-- The table of the theory does not fit in words (`Theory.encodable`).
  `certify` rejects it. -/
  | tooLarge
  /-- `certify` replies `.outOfBudget`: the check `check`, the row check, ran
  out of the work counter the budget gives it (`Api.certifyReport_outOfBudget`,
  `Api.certifyReport_outOfBudget_exhausted`). A larger budget may certify the
  theory, or may not. A row check that ends with a verdict is reported
  `.rejected`. `hint` is a diagnosis, not part of the verdict: when the refuter
  of `tamarin_theory_refute`, run with the same budget, finds a rule whose left
  side has two normal forms, it is `some (.confluence, r)` with `r` the index
  of that rule as for `rule`, and then the rules are not confluent and no
  budget will certify the theory (`Api.certifyReport_outOfBudget_hint`);
  otherwise it is `none`, which says nothing either way. This hint is not part
  of the contract. -/
  | outOfBudget (check : CertifyCheck) (rule : Option Nat) (hint : Option (CertifyCheck × Option Nat))
  /-- `certify` replies `.rejected`: the check `check` failed in a way no budget
  changes, and no budget accepts the theory. This does not say that the rules
  lack the properties `certify` certifies, only that this certifier cannot show
  them, except for the check `confluence`, whose failure shows that the rules
  are not confluent. -/
  | rejected (check : CertifyCheck) (rule : Option Nat)
  deriving DecidableEq, Repr

/-- The verdict a report gives: `.malformed`, `.tooLarge` and `.rejected` are
`.rejected`. -/
def CertifyReport.verdict : CertifyReport → CertifyVerdict
  | .accepted => .accepted
  | .outOfBudget .. => .outOfBudget
  | .malformed .. | .tooLarge | .rejected .. => .rejected

/-- The first user rule that contains a name or does not denote, when the
signature is valid. -/
def Theory.malformedRule (T : Theory) : Option Nat :=
  if !T.signature.valid then none
  else T.rules.findIdx? fun e =>
    e.1.hasName || e.2.hasName || (T.denote e.1).isNone || (T.denote e.2).isNone

/-- Why `certify T budget` replies as it does: the same verdict
(`Api.certifyReport_verdict`), with the first check that failed and the user
rule it failed on (advice; its explanations are not proved). The certifier
tries the Diffie–Hellman presentation of the rules when they contain the DH
rules, and then the presentation without it (`CertifiedTable.strategies`).
The row check (`CertifyCheck.rowCheck`) runs in a work counter of
`CertifiedTable.counter budget` units: when it runs out for a presentation
whose other checks pass and no presentation passes, the report is
`.outOfBudget` with the failure of the first such, and with what the refuter
of `tamarin_theory_refute`, run with the same budget, finds as a hint (a
diagnosis only: the verdict stays `.outOfBudget`). When every presentation
fails a check that reads no budget, or a row check that ended with `false`,
which it does at every budget, the report is `.rejected` with the failure of
the first one (DH when it applies, the one meant for those rules); when that
failure is the row check and the refuter of `tamarin_theory_refute`, run with
the same budget, finds a rule with two normal forms, the report is
`.rejected .confluence` instead. The refuter changes which check a report
names and the hint of an `.outOfBudget` report, never its verdict. -/
def certifyReport (T : Theory) (budget : Nat) : CertifyReport :=
  if !T.wellFormed then .malformed T.malformedRule
  else if !T.encodable then .tooLarge
  else
    let p := TamarinAlgebra.Theory.wirePacket T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules
    match TableWire.input p.ds p.ns p.es #[] with
    | none => .rejected .decoding none
    | some ⟨_, rs, _⟩ =>
      let builtin := T.signature.builtinRules.length
      let rule := fun (row : Option (Equation _)) => row.bind fun r =>
        (CertifiedTableReport.ruleIndex rs r).bind fun i => if i < builtin then none else some (i - builtin)
      match CertifiedTableReport.explain rs (clamp budget).toNat with
      | .accepted => .accepted
      | .outOfBudget f hint => .outOfBudget f.check (rule f.row) (hint.map fun g => (g.check, rule g.row))
      | .rejected f => .rejected f.check (rule f.row)

/-- The normal form of a term under the rules of the theory
(`tamarin_theory_reduce`), searched to depth `fuel`. The answer is the unique
normal form once `certify` accepted the theory (`Api.reduce_correct`). `.gaveUp`
when the rows of the call do not fit after those of the table
(`Theory.callFits`), or when a rewrite path from the term has at least `fuel`
steps: on a certified theory it answers whenever `fuel` bounds every path
(`Api.reduce_complete`). `.malformed` exactly when the theory is not well
formed or the term does not denote (`Api.reduce_malformed`). -/
def reduce (T : Theory) (t : Term) (fuel : Nat) : Reply Term :=
  let S := T.signature
  if !(T.wellFormed && (T.denote t).isSome) then .malformed
  else if !T.callFits [t] then .gaveUp
  else
    let e := encode S [t]
    let reply := Executable.theoryReduce never T.table.flags T.table.free T.table.ac T.table.nodes T.table.rules e.1
      (e.2.getD 0 0) (clamp fuel)
    match readTerm (dictionary S) reply with
    | some u => .answer (readback u)
    | none => .gaveUp

/-- The members of a family of variants, read by the variant check
(`Theory.Table.checkInput`) and written as bindings of the variables `keys`. -/
def readMembers (T : Theory) (keys : List Variable) (extra : Array (Array UInt64)) (roots : Array UInt64)
    (family : Array (Array UInt64)) : Option (List Subst) :=
  match T.table.checkInput extra roots family with
  | some ⟨_, _, _, members⟩ => some (members.map fun σ => keys.map fun v => (v, readback (σ.image v)))
  | none => none

/-- The further rows and the family of a reply `#[1, n]`, `n` rows, family of
`tamarin_theory_maude_variants`. -/
def splitFamily (reply : Array (Array UInt64)) : Option (Array (Array UInt64) × Array (Array UInt64)) :=
  match reply.toList with
  | header :: rest =>
    if header.size == 2 && header[0]! == 1 && decide (rest.length < UInt64.size) then
      some ((rest.take header[1]!.toNat).toArray, (rest.drop header[1]!.toNat).toArray)
    else none
  | [] => none

/-- The values of a variant: each term of the query under its substitution,
reduced. -/
def values (T : Theory) (ts : List Term) (fuel : Nat) (a : Subst) : Option Variant := do
  let vs ← ts.mapM fun t => match reduce T (t.subst a) fuel with
    | .answer u => some u
    | _ => none
  return ⟨a, vs⟩

/-- The operators of the Maude module of the signature `S`, in the order in
which tamarin-rs's module declares them, each as `(row, index, arity)` with the
row and the index of its rank word (`TamarinAlgebra.MaudeVariantsExport`): the
operators of the names of each sort (row 3, at the sort's code), `list`, `cons`
and `nil` (row 6), the builtin operators, the user free symbols, the user AC
symbols (here in the order of their indices; tamarin-rs orders them by name,
which changes only the order of the listing). -/
def maudeOperators (S : TamarinAlgebra.Theory.Signature) : List (Nat × Nat × Nat) :=
  let F := fun (id : UInt64) => id.toNat
  [(3, 1, 1), (3, 0, 1), (3, 2, 1), (3, 3, 1)] ++ (if S.nat then [(3, 4, 1)] else []) ++
    [(6, 0, 1), (6, 1, 2), (6, 2, 0)] ++
    (if S.mset then [(2, F TamarinAlgebra.Theory.AC.union, 2)] else []) ++
    (if S.dh then [(0, F TamarinAlgebra.Theory.Free.one, 0), (0, F TamarinAlgebra.Theory.Free.dhNeutral, 0),
      (0, F TamarinAlgebra.Theory.Free.exp, 2), (2, F TamarinAlgebra.Theory.AC.mult, 2),
      (0, F TamarinAlgebra.Theory.Free.inv, 1)] else []) ++
    (if S.bp then [(0, F TamarinAlgebra.Theory.Free.pmult, 2), (1, F TamarinAlgebra.Theory.C.em, 2)] else []) ++
    (if S.xor then [(0, F TamarinAlgebra.Theory.Free.zero, 0), (2, F TamarinAlgebra.Theory.AC.xor, 2)] else []) ++
    (if S.nat then [(0, F TamarinAlgebra.Theory.Free.tone, 0), (2, F TamarinAlgebra.Theory.AC.tplus, 2)] else []) ++
    (List.range S.free.size).map (fun i => (0, F TamarinAlgebra.Theory.base + i, (S.free.getD i 0).toNat)) ++
    (List.range S.ac.toNat).map (fun j => (2, F TamarinAlgebra.Theory.base + j, 2))

/-- The rank rows `tamarin_theory_maude_variants` takes, for the signature `S`:
Maude's term order on the module of `S` as tamarin-rs computes it
(`maude_ranks.rs`). An operator's rank is its arity times `2^24` plus its
position in `maudeOperators`; the variable symbols come after the operators, in
the order msg, fresh, pub, node, the sort `TOP`, the kind, nat; row 5 holds
Maude's index of each sort. Any ranks give a complete family
(`theoryMaudeVariants_correct`), but the search folds a variant only when the
ranks order terms totally: with equal ranks (the empty rows), the normal forms
of AC products are not unique, the checked subsumption of the folder fails, and
on queries such as `[x, y, x ⊕ y]` or `[exp(x, y)]` the search grows layer by
layer until its fuel runs out (`Tests/ApiRuleVariants.lean`). -/
def maudeRanks (S : TamarinAlgebra.Theory.Signature) : Array (Array UInt64) :=
  let setAt := fun (rows : Array (Array UInt64)) (row i : Nat) (rank : UInt64) =>
    rows.modify row fun r => (if r.size ≤ i then r ++ Array.replicate (i + 1 - r.size) 0 else r).set! i rank
  let ops := maudeOperators S
  let rows := ops.zipIdx.foldl (fun rows ((row, i, arity), n) =>
    setAt rows row i ((arity.toUInt64 <<< 24) ||| n.toUInt64)) (Array.replicate 7 #[])
  let created := ops.length.toUInt64
  -- the variable symbol of the kind, then of each sort by wire code: pub, fresh, msg, node, nat
  let rows := rows.set! 4 #[created + 5, created + 2, created + 1, created, created + 3, created + 6]
  rows.set! 5 #[0, 4, 5, 2, 3, 6]

/-- A complete family of variants of the terms `ts` under the rules of the
theory, each with its values (`tamarin_theory_maude_variants`, called with
Maude's ranks `maudeRanks`, whose family is
then reduced with `reduce`), searched with fuel `fuel`. Fuel 100 suffices for
the protocol rules of `Tests/ApiRuleVariants.lean`, Diffie–Hellman and bilinear
pairing included; tamarin-rs passes 1024; with fuel 12 the search gives up on
`[exp(x, y)]`. The call first requires `certify T fuel` to accept the theory, otherwise it
returns `.gaveUp` on well-formed inputs (`Api.variants_certified`). A variable a
variant introduces has an identifier from `2^63`. `.gaveUp` when the rows do
not fit, when the export gives up (its fuel or work runs out, the rules are not
AC-coherent, a structural check fails: no statement limits it), when its family
does not fit in words, or when `reduce` gives up on a value. `.malformed`
exactly when the theory is not well formed or a term does not denote
(`Api.variants_malformed`). -/
def variants (T : Theory) (ts : List Term) (fuel : Nat) : Reply (List Variant) :=
  let S := T.signature
  if !(T.wellFormed && (ts.mapM T.denote).isSome) then .malformed
  else if certify T fuel ≠ .accepted then .gaveUp
  else if !T.callFits ts then .gaveUp
  else
    let e := encode S ts
    let P := T.table.packet
    let reply := Executable.theoryMaudeVariants never T.table.flags T.table.free T.table.ac T.table.nodes
      T.table.rules e.1 e.2
      (maudeRanks S) (clamp fuel) P.ns P.es
    match splitFamily reply with
    | some (more, family) =>
      match readMembers T (Term.varsArgs ts).eraseDups (e.1 ++ more) e.2 family with
      | some members =>
        match members.mapM (values T ts fuel) with
        | some rows => .answer rows
        | none => .gaveUp
      | none => .gaveUp
    | none => .gaveUp

/-- The terms of a family of substitutions, in order: for each binding of
each member, the variable, then its image. -/
def familyTerms (family : List Subst) : List Term :=
  family.flatMap fun a => a.flatMap fun b => [.var b.1.id b.1.sort, b.2]

/-- The family rows of the variant check: given the roots of `familyTerms
family`, for each member the (variable row, image row) pairs of its bindings. -/
def familyRows (roots : List UInt64) : List Subst → List (Array UInt64)
  | [] => []
  | a :: rest => (roots.take (2 * a.length)).toArray :: familyRows (roots.drop (2 * a.length)) rest

/-- Checks that `family` is a complete family of variants of the terms `ts`
under the rules of the theory, and answers it with the values of each member
(`Api.variantsCheck_correct`, the conclusion of `Api.variants_correct`). It
requires `certify T fuel` to accept before invoking the wire checker. A
well-formed input without that certificate gives `.gaveUp`. It then
runs the variant check of the exports (`tamarin_theory_variant_check`) on the
family, at depth `fuel` and without a work limit, and reduces the query under
each member with `reduce`, as `variants` does.

It is meant for a proof that evaluates it, in the kernel, where the generator
behind `variants` does not (its memo tables are hash maps), or in compiled code:
compute the family by any untrusted means, for instance the substitutions of
the answer of the compiled `variants`, write it into the proof as a literal,
and prove `variantsCheck T ts family fuel = .answer rows`. In the kernel:
`rw [← variantsCheckK_eq]`, which computes the same reply in less time and
memory (`TamarinAlgebra/Api/Kernel.lean`), then `decide +kernel`; that checks a
family of a few members (pairing, encryption, small xor rules) but runs out of
memory on Diffie–Hellman and bilinear-pairing families of tens of members.
Those take `native_decide`, which adds an axiom to the proof (`lean/README.md`,
"The typed API"). A
substitution is as in `Subst`: a variable without a binding is sent to itself,
so the empty substitution `[]` is the identity variant. A binding of a variable
that occurs in no term of `ts` is checked but plays no part, and the answer
lists, for each member in order, its bindings of the variables of `ts` (each
variable once, in order of first occurrence) and their values.

`.gaveUp` when the rows of the query and the family do not fit in words, when
the check rejects the family (it is not complete, a member is not a variant, an
image does not have the sort of its variable) or does not reach a verdict
within `fuel`, or when `reduce` gives up on a value; it claims nothing.
`.malformed` exactly when the theory is not well formed or a term of `ts` or
of the family does not denote (`Api.variantsCheck_malformed`). -/
def variantsCheck (T : Theory) (ts : List Term) (family : List Subst) (fuel : Nat) : Reply (List Variant) :=
  let S := T.signature
  if !(T.wellFormed && (ts.mapM T.denote).isSome && ((familyTerms family).mapM T.denote).isSome) then
    .malformed
  else if certify T fuel ≠ .accepted then .gaveUp
  else if !T.callFits (ts ++ familyTerms family) then .gaveUp
  else
    let e := encode S (ts ++ familyTerms family)
    let roots := (encode S ts).2
    let rows := (familyRows (e.2.toList.drop ts.length) family).toArray
    let reply := Executable.theoryVariantCheck never T.table.flags T.table.free T.table.ac T.table.nodes
      T.table.rules e.1 roots rows (clamp fuel) 0
    if reply == #[#[1]] then
      match readMembers T (Term.varsArgs ts).eraseDups e.1 roots rows with
      | some members =>
        match members.mapM (values T ts fuel) with
        | some rows => .answer rows
        | none => .gaveUp
      | none => .gaveUp
    else .gaveUp

/-! ## The symbols and names of a theory

`Theory.Sig T` has three kinds of symbols, free (`FreeSym`), commutative
(`CSym`) and AC (`ACSym`), and its atoms are the names. `Theory.freeSym`,
`Theory.cSym` and `Theory.acSym` say which `Symbol` writes each symbol, and
`Theory.freeSymbols`, `Theory.cSymbols` and `Theory.acSymbols` list the
symbols of each kind as `Symbol`s, as data a client can iterate over in a
Boolean check; `Theory.name` and `Theory.nameOf` go between names and their
identifier and sort. What they mean is stated in `TamarinAlgebra/Contract.lean`
(`Api.sig_symbols`, `Api.sig_injective`, `Api.sig_sorts`, `Api.sig_names`). -/

/-- The symbol that writes a free symbol of the theory. -/
def Theory.freeSym (T : Theory) : T.Sig.FreeSym → Symbol
  | .inl f => Symbol.ofCode 2 f.val
  | .inr f => nomatch f

/-- The symbol that writes a commutative symbol of the theory. -/
def Theory.cSym (T : Theory) : T.Sig.CSym → Symbol
  | .inl f => Symbol.ofCode 3 f.val
  | .inr f => nomatch f

/-- The symbol that writes an AC symbol of the theory. -/
def Theory.acSym (T : Theory) : T.Sig.ACSym → Symbol
  | .inl f => Symbol.ofCode 4 f.val
  | .inr f => nomatch f

/-- The free symbols of the theory, each with its number of arguments: the
declared symbols of kind free (`TamarinAlgebra.Theory.Signature.symbols`), in
their order. -/
def Theory.freeSymbols (T : Theory) : List (Symbol × Nat) :=
  T.signature.symbols.filterMap fun d =>
    if d.kind == 2 then some (Symbol.ofCode 2 d.id, d.inputs.length) else none

/-- The commutative symbols of the theory, each binary. -/
def Theory.cSymbols (T : Theory) : List Symbol :=
  T.signature.symbols.filterMap fun d => if d.kind == 3 then some (Symbol.ofCode 3 d.id) else none

/-- The AC symbols of the theory, each binary. -/
def Theory.acSymbols (T : Theory) : List Symbol :=
  T.signature.symbols.filterMap fun d => if d.kind == 4 then some (Symbol.ofCode 4 d.id) else none

/-- The name with identifier `id` and sort `s`, the atom `.name id s` denotes. -/
def Theory.name (T : Theory) (id : Nat) (s : SortId) : T.Sig.Atom := .inr (id, s)

/-- The identifier and the sort of a name. -/
def Theory.nameOf (T : Theory) : T.Sig.Atom → Nat × SortId
  | .inl a => absurd a.property List.not_mem_nil
  | .inr a => a

/-! ## Equality modulo the axioms -/

/-- Equality with explicit handling of invalid terms and word limits. Only
`.answer false` establishes disequality of the denotations. -/
def Theory.equalModBChecked (T : Theory) (x y : Term) : Reply Bool :=
  match matchTerms T [(x, y)] [] with
  | .answer xs => .answer (!xs.isEmpty)
  | .gaveUp => .gaveUp
  | .malformed => .malformed

/-- Whether two terms denote terms equal modulo the axioms of the theory's
symbols (`EquivB`): the matcher finds a match of `x` on `y` that binds no
variable. Its rules play no part. `false` also when `matchTerms` does not
answer: when the signature is not valid, a term does not denote or the rows of
the two terms do not fit in words (`Api.equalModB_iff`). -/
def Theory.equalModB (T : Theory) (x y : Term) : Bool :=
  match matchTerms T [(x, y)] [] with
  | .answer (_ :: _) => true
  | _ => false

end TamarinAlgebra.Api
