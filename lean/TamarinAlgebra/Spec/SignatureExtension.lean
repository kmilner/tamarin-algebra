import TamarinAlgebra.Spec.Unification

/-!
# Extending a signature

`joined s x` adds the operators and names of `x` to the signature `s`;
`embed`, `liftSubst` and `query` carry terms, substitutions and problems over.
The `_ambient` statements of the contract say that an answer stays correct in
every such extension: a caller's terms may hold names the request never
mentioned.
-/

namespace TamarinAlgebra.SignatureExtension
variable {s x : Signature}

/-- Disjoint additional declarations may use any arities and sort profiles. -/
abbrev joined (s x : Signature) : Signature where
  FreeSym := Sum s.FreeSym x.FreeSym
  CSym := Sum s.CSym x.CSym
  ACSym := Sum s.ACSym x.ACSym
  Atom := Sum s.Atom x.Atom
  arity := Sum.elim s.arity x.arity
  inputSort := fun f => match f with | .inl g => s.inputSort g | .inr g => x.inputSort g
  outputSort := Sum.elim s.outputSort x.outputSort
  cSort := Sum.elim s.cSort x.cSort
  acSort := Sum.elim s.acSort x.acSort
  atomSort := Sum.elim s.atomSort x.atomSort

def embed (x : Signature) : Term s → Term (joined s x)
  | .var v => .var v
  | .atom a => .atom (.inl a)
  | .free f as => .free (.inl f) fun i => embed x (as i)
  | .comm f a b => .comm (.inl f) (embed x a) (embed x b)
  | .ac f a b => .ac (.inl f) (embed x a) (embed x b)

theorem embed_sort {t : Term s} {k} (h : HasSort t k) : HasSort (embed x t) k := by
  induction h with
  | var => exact .var _
  | atom => exact .atom _
  | free _ _ _ ih => exact .free _ _ ih
  | comm _ _ _ _ _ ih ik => exact .comm _ _ _ ih ik
  | ac _ _ _ _ _ ih ik => exact .ac _ _ _ ih ik
  | widen _ h ih => exact .widen ih h

def liftSubst (x : Signature) (σ : Substitution s) : Substitution (joined s x) where
  image v := embed x (σ.image v)
  support := σ.support
  outside v hv := by rw [σ.outside v hv]; rfl
  sorted v := embed_sort (σ.sorted v)

def query (x : Signature) (p : Problem s) : Problem (joined s x) :=
  p.map fun e => ⟨embed x e.lhs,embed x e.rhs⟩

end TamarinAlgebra.SignatureExtension
