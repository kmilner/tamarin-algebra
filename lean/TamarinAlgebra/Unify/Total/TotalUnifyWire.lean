import TamarinAlgebra.Unify.Mixed.MixedUnification
import TamarinAlgebra.Unify.Total.UnifyExists
import TamarinAlgebra.Wire.WordEncoding
import TamarinAlgebra.Runtime.Wire.Whole
import TamarinAlgebra.Spec.Wire.Dictionary
import TamarinAlgebra.Wire.KernelDecode

/-! The ordinary-unification packet uses a per-query symbol dictionary
(`Spec/Wire/Dictionary.lean` reads it). Here: writing answers back as words,
and the total unifier on a decoded packet. Sorting is imposed on substitution
images by the unifier. -/
namespace TamarinAlgebra.TotalUnifyWire
open Whole

theorem sortOf_code (s : SortId) : sortOf (sortCode s) = s := by cases s <;> decide

def write {d : Dictionary} : Term d.sig → Option (List Token)
  | .var v => do return [⟨0,← WordEncoding.pack v.id,sortCode v.sort⟩]
  | .atom a => some [⟨1,a.val.1,sortCode a.val.2⟩]
  | .free f args => do
    let code ← (List.finRange _).mapM fun i => write (args i)
    return code.flatten ++ [⟨2,f.val,← WordEncoding.pack (d.sig.arity f)⟩]
  | .comm f l r => do return (← write l) ++ (← write r) ++ [⟨3,f.val,2⟩]
  | .ac f l r => do return (← write l) ++ (← write r) ++ [⟨4,f.val,2⟩]

def binding {d : Dictionary} (σ : Substitution d.sig) (v : Variable) : Option (Array UInt64) := do
  return ((← WordEncoding.pack v.id) :: sortCode v.sort :: (← write (σ.image v)).flatMap Token.words).toArray

/-- Append the words of a term to a buffer, without the intermediate token lists. -/
private def emit {d : Dictionary} : Term d.sig → Array UInt64 → Option (Array UInt64)
  | .var v, acc => (WordEncoding.pack v.id).map fun id => ((acc.push 0).push id).push (sortCode v.sort)
  | .atom a, acc => some (((acc.push 1).push a.val.1).push (sortCode a.val.2))
  | .free f args, acc => do
    let acc ← (List.finRange _).foldlM (fun acc i => emit (args i) acc) acc
    let n ← WordEncoding.pack (d.sig.arity f)
    return ((acc.push 2).push f.val).push n
  | .comm f l r, acc => do
    let acc ← emit l acc
    let acc ← emit r acc
    return ((acc.push 3).push f.val).push 2
  | .ac f l r, acc => do
    let acc ← emit l acc
    let acc ← emit r acc
    return ((acc.push 4).push f.val).push 2

private def words (ts : List Token) : Array UInt64 := (ts.flatMap Token.words).toArray

private theorem words_append (xs ys : List Token) : words (xs ++ ys) = words xs ++ words ys := by
  simp [words]

private theorem push3 (acc : Array UInt64) (a b c : UInt64) :
    ((acc.push a).push b).push c = acc ++ #[a,b,c] := by
  apply Array.toList_inj.mp
  simp

private theorem emit_fold {d : Dictionary} {ι : Type} (args : ι → Term d.sig)
    (ih : ∀ i acc, emit (args i) acc = (write (args i)).map fun ts => acc ++ words ts)
    (is : List ι) (acc : Array UInt64) :
    is.foldlM (fun acc i => emit (args i) acc) acc =
      (is.mapM fun i => write (args i)).map fun cs => acc ++ words cs.flatten := by
  induction is generalizing acc with
  | nil => simp [words]
  | cons i is step =>
    rw [List.foldlM_cons, List.mapM_cons, ih]
    cases write (args i) with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, step]
      cases is.mapM (fun i => write (args i)) with
      | none => rfl
      | some cs => simp [words_append, Array.append_assoc]

private theorem emit_eq {d : Dictionary} (t : Term d.sig) (acc : Array UInt64) :
    emit t acc = (write t).map fun ts => acc ++ words ts := by
  induction t generalizing acc with
  | var v =>
    simp only [emit, write]
    cases WordEncoding.pack v.id <;> simp [words, Token.words, push3]
  | atom a => simp [emit, write, words, Token.words, push3]
  | free f args ih =>
    simp only [emit, write, bind_pure_comp, Option.bind_eq_bind]
    rw [emit_fold args ih]
    cases (List.finRange _).mapM (fun i => write (args i)) with
    | none => rfl
    | some cs =>
      cases WordEncoding.pack (d.sig.arity f) <;> simp [words, Token.words, push3]
  | comm f l r il ir | ac f l r il ir =>
    simp only [emit, write, il, ir, bind_pure_comp, Option.bind_eq_bind]
    cases write l with
    | none => rfl
    | some a =>
      cases write r with
      | none => rfl
      | some b => simp [words, Token.words, push3]

/-- `binding` writing the image straight into the row. -/
private def bindingDirect {d : Dictionary} (σ : Substitution d.sig) (v : Variable) :
    Option (Array UInt64) := do
  let id ← WordEncoding.pack v.id
  emit (σ.image v) #[id, sortCode v.sort]

@[csimp] private theorem binding_eq_direct : @binding = @bindingDirect := by
  funext d σ v
  simp only [binding, bindingDirect, emit_eq, bind_pure_comp, Option.bind_eq_bind]
  cases WordEncoding.pack v.id with
  | none => rfl
  | some id =>
    cases write (σ.image v) with
    | none => rfl
    | some ts => simp [words]

def arm {d : Dictionary} (vs : List Variable) (σ : Substitution d.sig) : Option (List (Array UInt64)) := do
  return #[] :: (← vs.mapM (binding σ))

def pack {d : Dictionary} (p : Problem d.sig) (answers : List (Substitution d.sig)) :
    Option (Array (Array UInt64)) := do
  return (#[1] :: (← answers.mapM (arm p.variables.eraseDups)).flatten).toArray

/-- `pack` removing repeated variables bucket by bucket. -/
private def packBucketed {d : Dictionary} (p : Problem d.sig) (answers : List (Substitution d.sig)) :
    Option (Array (Array UInt64)) := do
  return (#[1] :: (← answers.mapM (arm (Buckets.dedup Variable.id p.variables))).flatten).toArray

@[csimp] private theorem pack_eq_bucketed : @pack = @packBucketed := by
  funext d p answers
  simp only [pack, packBucketed, Buckets.dedup_eq]

/-- A variable or a product at the root. -/
def sumLike {d : Dictionary} : Term d.sig → Bool
  | .var _ | .ac _ _ _ => true
  | _ => false

/-- The operands of a product at its root, counted along the right spine up
to the given bound. -/
def spine {d : Dictionary} : Nat → Term d.sig → Nat
  | 0, _ => 0
  | fuel + 1, .ac _ _ r => 1 + spine fuel r
  | _ + 1, _ => 1

/-- Operands of a product from which a query is examined before listing. -/
def wideProduct : Nat := 8

/-! ### Settled answers

The derived `DecidableEq Variable` casts its positive answer along the equality
of the identifiers (`h ▸`). The kernel reduces that cast by checking the two
identifiers definitionally equal as they are written, before evaluating them.
`DistinctAnswers.distinct` compares the images of different answers, whose
variables are written by different closures, and that check unfolds both
sides in step: the 25 answers of `x + y + z = u + v` took the kernel more than
50 minutes. `settle` rewrites every variable of a term with the identifier and
sort it evaluates to, so that equal variables are written alike (a numeral and
a constructor). It is the identity (`settle_eq`). -/

/-- A variable of the given sort, written with its evaluated identifier. -/
private def settleId (k : SortId) : Nat → Variable
  | 0 => ⟨0, k⟩
  | n + 1 => ⟨n + 1, k⟩

private def settleVariable (v : Variable) : Variable :=
  match v.sort with
  | .pub => settleId .pub v.id
  | .fresh => settleId .fresh v.id
  | .msg => settleId .msg v.id
  | .node => settleId .node v.id
  | .nat => settleId .nat v.id

private def settle {s : Signature} : Term s → Term s
  | .var v => .var (settleVariable v)
  | .atom a => .atom a
  | .free f xs => .free f fun i => settle (xs i)
  | .comm f a b => .comm f (settle a) (settle b)
  | .ac f a b => .ac f (settle a) (settle b)

private theorem settle_eq {s : Signature} (t : Term s) : settle t = t := by
  have var (v : Variable) : settleVariable v = v := by
    obtain ⟨n, k⟩ := v
    cases k <;> cases n <;> rfl
  induction t with
  | var v => simp only [settle, var]
  | atom => rfl
  | free f xs ih => simp only [settle]; exact congrArg _ (funext ih)
  | comm f a b ia ib | ac f a b ia ib => simp only [settle, ia, ib]

/-- The same substitution, its images settled. -/
private def settled {s : Signature} (σ : Substitution s) : Substitution s where
  image v := settle (σ.image v)
  support := σ.support
  outside v h := by rw [settle_eq]; exact σ.outside v h
  sorted v := by rw [settle_eq]; exact σ.sorted v

private theorem settled_eq {s : Signature} (σ : Substitution s) : settled σ = σ := by
  obtain ⟨img, sup, out, srt⟩ := σ
  simp only [settled, Substitution.mk.injEq, and_true]
  exact funext fun v => settle_eq _

variable [Interrupt]

/-- The family of the unifier, or the empty family when the linear residuals
of the query already show that it has no unifier. Only a query between sums
with a product of at least `wideProduct` operands and at least 32 variable
occurrences is examined first: listing refutes another one as fast, and the
examination would repeat its free factoring. -/
def family {d : Dictionary} (p : Problem d.sig) : List (Substitution d.sig) :=
  if (p.all fun e => sumLike e.lhs && sumLike e.rhs) &&
      (p.any fun e => wideProduct ≤ spine wideProduct e.lhs || wideProduct ≤ spine wideProduct e.rhs) &&
      32 ≤ p.variables.length &&
      UnifyExists.fast UnifyExists.depth p == some false then []
  else (MixedUnification.verified (s := d.sig)).solve p trivial []

/-- `family`, with `MixedUnification.verified` unfolded
(`MixedUnification.verified_solve`) and the answers settled before repeated
ones are removed: what the kernel evaluates for `run`. Compiled code runs
`family` (`familySettled_eq_family`). -/
-- Nothing in it needs `noncomputable`: it is there so that no code is generated for it and a
-- compiled caller fails to compile unless the `@[csimp]` `familySettled_eq_family` makes it run `family`.
noncomputable def familySettled {d : Dictionary} (p : Problem d.sig) : List (Substitution d.sig) :=
  if (p.all fun e => sumLike e.lhs && sumLike e.rhs) &&
      (p.any fun e => wideProduct ≤ spine wideProduct e.lhs || wideProduct ≤ spine wideProduct e.rhs) &&
      32 ≤ p.variables.length &&
      UnifyExists.fast UnifyExists.depth p == some false then []
  else if p.any NarrowingClash.quick then []
  else DistinctAnswers.distinct p
    ((FreeFactoring.solve (MixedUnification.forcing (s := d.sig) MixedUnification.rounds) p []).map settled)

theorem familySettled_eq {d : Dictionary} (p : Problem d.sig) : familySettled p = family p := by
  have : (settled : Substitution d.sig → Substitution d.sig) = id := funext settled_eq
  rw [familySettled, family, MixedUnification.verified_solve (s := d.sig), this, List.map_id]

omit [Interrupt] in
@[csimp] theorem familySettled_eq_family : @familySettled = @family := by
  funext _ d p
  exact familySettled_eq p

theorem family_correct {d : Dictionary} (p : Problem d.sig) :
    (Outcome.complete (family p)).CorrectIn p [] := by
  unfold family
  split
  · next none =>
    refine ⟨(complete_empty_iff p).mpr fun yes => ?_, by simp [Outcome.answers], by simp [Outcome.answers]⟩
    have verdict : UnifyExists.fast UnifyExists.depth p = some false := by
      simpa using (Bool.and_eq_true_iff.mp none).2
    have := (UnifyExists.fast_sound _ p false verdict).mpr yes
    cases this
  · exact MixedUnification.unify_correct rfl

theorem family_subset {d : Dictionary} (p : Problem d.sig) :
    ∀ σ ∈ family p, σ ∈ (MixedUnification.verified (s := d.sig)).solve p trivial [] := by
  unfold family
  split
  · intro σ h; cases h
  · exact fun _ h => h

/-- The reply of the total unifier: the family of the decoded query, written
back (`run_eq`). It reads the query with `inputR` and lists `familySettled`,
which are `input` and `family`, so that the kernel evaluates it in reasonable
time. -/
def run (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    Array (Array UInt64) :=
  (do
    let ⟨_,p⟩ ← inputR decls nodes roots
    pack p (familySettled p)).getD #[#[0]]

theorem run_eq (decls : Array UInt64) (nodes : Array (Array UInt64)) (roots : Array UInt64) :
    run decls nodes roots = (do
      let ⟨_,p⟩ ← input decls nodes roots
      pack p (family p)).getD #[#[0]] := by
  simp only [run, familySettled_eq, inputR_eq]

end TamarinAlgebra.TotalUnifyWire
