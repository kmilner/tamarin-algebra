import Std

/-! All sublists of a list, in a fixed order, as the AC coverage and the
branch enumerations of the signed DH blocks enumerate them. -/
namespace TamarinAlgebra.FlatMatchSearch

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => let rest := sublists as; rest ++ rest.map (a :: ·)

end TamarinAlgebra.FlatMatchSearch
