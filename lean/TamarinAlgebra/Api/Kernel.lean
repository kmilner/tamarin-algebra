import TamarinAlgebra.Api.Variants

/-! # `variantsCheck` for a proof that evaluates it in the kernel

`variantsCheck` writes its terms with `Array.push` (`encode`) and hands them
to the export, which moves the rows with `Array.mapIdx` (`Theory.moveRows`).
In the kernel an array is a list: a push walks the list built by the pushes
before it and a size counts it. On the 48 members of the family of
`exp(x, y)` the kernel took 24 s to write the rows, and 73 s and 9 GB to write
and read them; `readMembers` read the call a second time. `variantsCheckK`
computes the same reply (`variantsCheckK_eq`): it writes the rows to a list in
reverse with a counter (`encodeK`, which is `encode`), moves them with a list
map (`moveRowsK`, which is `Theory.moveRows`), reads the call once and takes
the members from that reading; there the kernel reads the 48 members in about
8 s and 1 GB. A proof of `variantsCheck T ts family fuel = .answer rows`
rewrites its goal with `← variantsCheckK_eq` and closes it by `decide +kernel`.

Nothing here is part of the contract: the reply is that of `variantsCheck`,
whose statements hold unchanged. -/

namespace TamarinAlgebra.Api

mutual
/-- `Term.rows`, on the rows in reverse and their number. -/
def Term.rowsK (S : TamarinAlgebra.Theory.Signature) :
    Term → List (Array UInt64) × Nat → List (Array UInt64) × Nat
  | .var id s, (rows, n) => (#[0, id.toUInt64, sortWord s] :: rows, n + 1)
  | .name id s, (rows, n) => (#[1, id.toUInt64, sortWord s] :: rows, n + 1)
  | .app f args, acc =>
    let code := (f.code S).getD (0, 0)
    let (rows, n, children) := Term.argRowsK S args acc []
    (⟨code.1 :: code.2 :: children.reverse⟩ :: rows, n + 1)

/-- `Term.argRows`, on the rows and the roots in reverse and the number of rows. -/
def Term.argRowsK (S : TamarinAlgebra.Theory.Signature) :
    List Term → List (Array UInt64) × Nat → List UInt64 → List (Array UInt64) × Nat × List UInt64
  | [], (rows, n), roots => (rows, n, roots)
  | t :: ts, acc, roots =>
    let (rows, n) := t.rowsK S acc
    Term.argRowsK S ts (rows, n) ((n - 1).toUInt64 :: roots)
end

/-- `encode`, written to lists (`encodeK_eq`). -/
def encodeK (S : TamarinAlgebra.Theory.Signature) (ts : List Term) : Array (Array UInt64) × Array UInt64 :=
  let (rows, _, roots) := Term.argRowsK S ts ([], 0) []
  (⟨rows.reverse⟩, ⟨roots.reverse⟩)

mutual
theorem rowsK_eq (S : TamarinAlgebra.Theory.Signature) :
    ∀ (t : Term) (R : Array (Array UInt64)),
      t.rowsK S (R.toList.reverse, R.size) = ((t.rows S R).toList.reverse, (t.rows S R).size)
  | .var id s, R => by simp [Term.rowsK, Term.rows]
  | .name id s, R => by simp [Term.rowsK, Term.rows]
  | .app f args, R => by
    have h := argRowsK_eq S args R #[]
    simp only [List.reverse_nil] at h
    simp only [Term.rowsK, Term.rows, h, Array.toList_push, List.reverse_append, List.reverse_reverse,
      Array.size_push]
    simp

theorem argRowsK_eq (S : TamarinAlgebra.Theory.Signature) :
    ∀ (ts : List Term) (R : Array (Array UInt64)) (roots : Array UInt64),
      Term.argRowsK S ts (R.toList.reverse, R.size) roots.toList.reverse =
        ((Term.argRows S ts R roots).1.toList.reverse, (Term.argRows S ts R roots).1.size,
          (Term.argRows S ts R roots).2.toList.reverse)
  | [], R, roots => by simp [Term.argRowsK, Term.argRows]
  | t :: ts, R, roots => by
    have h := rowsK_eq S t R
    have k := argRowsK_eq S ts (t.rows S R) (roots.push ((t.rows S R).size - 1).toUInt64)
    simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] at k
    simp only [Term.argRowsK, Term.argRows, h, k]
end

theorem encodeK_eq (S : TamarinAlgebra.Theory.Signature) (ts : List Term) : encodeK S ts = encode S ts := by
  have h := argRowsK_eq S ts #[] #[]
  simp only [List.reverse_nil, Array.size_empty] at h
  simp only [encodeK, encode, h, List.reverse_reverse]

/-- A row of a block placed after `off` rows, at row `k` of the block. -/
def moveOne (off k : Nat) (row : Array UInt64) : Array UInt64 :=
  match row.toList with
  | kind :: id :: children =>
    if kind ≤ 1 then row else ⟨kind :: id :: children.map (TamarinAlgebra.Theory.place off k)⟩
  | _ => row

/-- The rows of a block placed after `off` rows, from row `k` of the block on. -/
def moveFrom (off : Nat) : Nat → List (Array UInt64) → List (Array UInt64)
  | _, [] => []
  | k, row :: rest => moveOne off k row :: moveFrom off (k + 1) rest

/-- `Theory.moveRows` on lists (`moveRowsK_eq`). -/
def moveRowsK (off : Nat) (rows : Array (Array UInt64)) : Array (Array UInt64) :=
  ⟨moveFrom off 0 rows.toList⟩

private theorem moveFrom_eq (off : Nat) :
    ∀ (rows : List (Array UInt64)) (k : Nat), moveFrom off k rows = rows.mapIdx (fun i row => moveOne off (k + i) row)
  | [], _ => rfl
  | row :: rest, k => by
    rw [List.mapIdx_cons, moveFrom, moveFrom_eq off rest (k + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

theorem moveRowsK_eq (off : Nat) (rows : Array (Array UInt64)) :
    moveRowsK off rows = TamarinAlgebra.Theory.moveRows off rows := by
  unfold moveRowsK TamarinAlgebra.Theory.moveRows
  apply Array.ext'
  rw [Array.toList_mapIdx, moveFrom_eq off rows.toList 0]
  simp only [Nat.zero_add]
  congr 1

/-- `variantsCheck`, computed so that the kernel evaluates it in less time
and memory (`variantsCheckK_eq`): the rows are written to lists, the call is
read once (`SessionVariantCheckWire.inputR`, as the export reads it) and the
members are taken from that reading. -/
def variantsCheckK (T : Theory) (ts : List Term) (family : List Subst) (fuel : Nat) : Reply (List Variant) :=
  let S := T.signature
  if !(T.wellFormed && (ts.mapM T.denote).isSome && ((familyTerms family).mapM T.denote).isSome) then
    .malformed
  else
    let e := encodeK S (ts ++ familyTerms family)
    let p := T.table.packet
    if !(T.encodable && (Term.fitsArgs (ts ++ familyTerms family) && decide (e.1.size < UInt64.size)) &&
        decide (p.ns.size + e.1.size < UInt64.size)) then .gaveUp
    else
      let n := e.1.size
      let roots := (encodeK S ts).2
      let rows := familyRows (e.2.toList.drop ts.length) family
      match SessionVariantCheckWire.inputR p.ds p.ns p.es (moveRowsK p.ns.size e.1)
          (roots.map (TamarinAlgebra.Theory.place p.ns.size n))
          ⟨rows.map (·.map (TamarinAlgebra.Theory.place p.ns.size n))⟩ with
      | none => .gaveUp
      | some ⟨_, rs, q, members⟩ =>
        match VariantCertificate.check (TableAmbient.liftRules rs) q members (clamp fuel).toNat (0 : UInt64).toNat with
        | .accepted =>
          let keys := (Term.varsArgs ts).eraseDups
          match (members.map fun σ => keys.map fun v => (v, readback (σ.image v))).mapM (values T ts fuel) with
          | some rows => .answer rows
          | none => .gaveUp
        | _ => .gaveUp

private theorem run_check {T : Theory} (valid : T.table.valid = true) (E : Array (Array UInt64))
    (roots : Array UInt64) (R : List (Array UInt64)) (fuel : Nat) :
    Executable.theoryVariantCheck never T.table.flags T.table.free T.table.ac T.table.nodes
        T.table.rules E roots R.toArray (clamp fuel) 0 =
      match SessionVariantCheckWire.inputR T.table.packet.ds T.table.packet.ns T.table.packet.es
          (TamarinAlgebra.Theory.moveRows T.table.packet.ns.size E)
          (roots.map (TamarinAlgebra.Theory.place T.table.packet.ns.size E.size))
          (R.toArray.map (·.map (TamarinAlgebra.Theory.place T.table.packet.ns.size E.size))) with
      | none => #[#[0]]
      | some ⟨_, rs, q, members⟩ => VariantCheckWire.reply
          (VariantCertificate.check (TableAmbient.liftRules rs) q members (clamp fuel).toNat
            (0 : UInt64).toNat) := by
  unfold Executable.theoryVariantCheck Executable.sessionVariantCheck Executable.sessionVariantCheckFor
  rw [Interrupt.run_quiet rfl, TamarinAlgebra.Theory.wirePacket_valid valid]
  rfl

private theorem read_members {T : Theory} (valid : T.table.valid = true) (keys : List Variable)
    (E : Array (Array UInt64)) (roots : Array UInt64) (R : List (Array UInt64)) :
    readMembers T keys E roots R.toArray =
      match SessionVariantCheckWire.inputR T.table.packet.ds T.table.packet.ns T.table.packet.es
          (TamarinAlgebra.Theory.moveRows T.table.packet.ns.size E)
          (roots.map (TamarinAlgebra.Theory.place T.table.packet.ns.size E.size))
          (R.toArray.map (·.map (TamarinAlgebra.Theory.place T.table.packet.ns.size E.size))) with
      | some ⟨_, _, _, members⟩ => some (members.map fun σ => keys.map fun v => (v, readback (σ.image v)))
      | none => none := by
  unfold readMembers
  rw [← TamarinAlgebra.Theory.wire_check, SessionVariantCheckWire.inputR_eq,
    TamarinAlgebra.Theory.wirePacket_valid valid]
  rfl

private theorem map_mk {α β : Type} (f : α → β) (l : List α) : (⟨l.map f⟩ : Array β) = l.toArray.map f := by
  simp

theorem variantsCheckK_eq (T : Theory) (ts : List Term) (family : List Subst) (fuel : Nat) :
    variantsCheckK T ts family fuel = variantsCheck T ts family fuel := by
  unfold variantsCheckK variantsCheck
  simp only [encodeK_eq, moveRowsK_eq, map_mk]
  split
  · rfl
  next wf =>
    have valid : T.table.valid = true := by
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Theory.wellFormed] at wf
      exact wf.1.1.1
    simp only [Theory.callFits, Api.encodable]
    split
    next h => simp only [h, ↓reduceIte]
    next h =>
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [run_check valid, read_members valid]
      split
      next _ hD => simp only [hD]; rfl
      next _ _ rules qs ms hD =>
        simp only [hD]
        generalize VariantCertificate.check (TableAmbient.liftRules rules) qs ms (clamp fuel).toNat
          (UInt64.toNat 0) = v
        cases v <;> rfl

end TamarinAlgebra.Api
