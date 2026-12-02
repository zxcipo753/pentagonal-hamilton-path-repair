import PentMatchingMove

namespace CubicTrap.PentagonFactor
/-- Number of used undirected matching edges in precisely one of two paths.
The two multiset differences also define this quantity for lists with repetitions. -/
noncomputable def matchingDifference {α : Type} (m : α → α) (P T : List α) : Nat := by
  classical
  exact (matchingEdges m P - matchingEdges m T).card + (matchingEdges m T - matchingEdges m P).card
end CubicTrap.PentagonFactor
