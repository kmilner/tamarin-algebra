import Std

/-! Deliberately simple complete reference search. Candidate optimizations may
replace this search, but CI fixes its semantic matching obligations separately.
Rows are indexed by request-local variable IDs, never by raw Rust LVar.idx.
-/
namespace Tamarin.FlatMatchSearch

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => let rest := sublists as; rest ++ rest.map (a :: ·)

end Tamarin.FlatMatchSearch
