import TamarinAlgebra.Rewrite.Rewriting

/-! A reusable bounded normalization driver. A reducer may choose any rewrite
strategy or specialized kernel. Its `done` case must establish irreducibility
modulo the whole theory, not merely failure to find a syntactic root match.
This matters for AC: reassociation can expose a redex across child boundaries.
-/
namespace TamarinAlgebra.Rewriting
variable {sig : Signature}

inductive Progress (sig : Signature) where
  | done (term : Term sig)
  | next (term : Term sig)
  | stopped (reason : StopReason) (term : Term sig)

def Progress.Correct (root : Root sig) (input : Term sig) : Progress sig → Prop
  | .done result => NormalForm root input result
  | .next result => Reduces root input result ∧ ∀ s, HasSort input s → HasSort result s
  | .stopped _ result => Reduces root input result

def normalizeFuel (reduce : Term sig → Progress sig) : Nat → Term sig → NormalizeResult sig
  | 0, t => .stopped .resourceLimit t
  | fuel + 1, t => match reduce t with
    | .done u => .complete u
    | .next u => normalizeFuel reduce fuel u
    | .stopped reason u => .stopped reason u

/-- A rank proof supplies completion; correctness alone permits an endless
sequence of `next` results. The driver never treats a bound as such a proof. -/
def Decreases (reduce : Term sig → Progress sig) (rank : Term sig → Nat) : Prop :=
  ∀ t, match reduce t with
  | .done _ => True
  | .next u => rank u < rank t
  | .stopped _ _ => False

end TamarinAlgebra.Rewriting
