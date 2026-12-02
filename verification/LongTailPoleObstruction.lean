import LongTailSwitch
import FirstContactObstruction

namespace CubicTrap.HaarPentagon.LongTail110.FirstRow
open Posa PosaExchange SharpRepair PentagonFactor OriginalContact110 UnicyclicContact110
open WrongWay110 (h f)

private abbrev W := Vertex 11
private abbrev K := withoutEdge G f (mate param f)
private abbrev P := start 0
private def corridors : Fin 3 → List W :=
  ![(P.take 27).reverse,(P.drop 28).take 39,(P.drop 68).reverse]

/-- The two indicated edges are available chords on the actual first order.
The three complementary lengths are 27,39,41. -/
theorem first_layout :
    CrossedContacts.layout (vtx 97) (vtx 67) corridors 0 1 2 = P ∧
    K (vtx 68) (vtx 67) = true ∧ K (vtx 17) (vtx 97) = true ∧
    P.head? = some (vtx 68) ∧ P.getLast? = some (vtx 17) ∧
    P.idxOf (vtx 97) = 27 ∧ P.idxOf (vtx 67) = 67 ∧
    (List.ofFn fun i => (corridors i).length) = [27,39,41] := by decide +kernel

/-- Every neighbour of either pole misses both full hole-facing blocks
and is not adjacent to the hole. -/
theorem pole_neighbours :
    ∀ v : W, G (vtx 67) v = true ∨ G (vtx 97) v = true →
      G v h = false ∧ ∀ two : Bool, v.1 ≠ facing two := by decide +kernel

/-- In every one of the six crossed-contact orders both tips miss the
two hole-facing blocks and neither permits direct extension. -/
theorem all_layouts_miss (i m j : Fin 3) (im : i ≠ m) (mj : m ≠ j) (ij : i ≠ j) :
    let order := CrossedContacts.layout (vtx 97) (vtx 67) corridors i m j
    let misses := fun v : W => G v h = false ∧ ∀ two : Bool, v.1 ≠ facing two
    (∃ a, order.head? = some a ∧ misses a) ∧ (∃ d, order.getLast? = some d ∧ misses d) := by
  revert i m j
  decide +kernel

/-- In the donor order starting at 77 its matching partner 52 precedes the
pivot. The pivot predecessor 66 belongs to a different pentagon from 52. -/
theorem transfer_cut_misses :
    let U := rightOrder 0
    U.head? = some (vtx 77) ∧ mate param (vtx 77) = vtx 52 ∧
    U.idxOf (vtx 52) < U.idxOf (vtx 67) ∧
    U[U.idxOf (vtx 67) - 1]? = some (vtx 66) ∧ (vtx 66).1 ≠ (vtx 52).1 := by decide +kernel

end CubicTrap.HaarPentagon.LongTail110.FirstRow

#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.first_layout
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.pole_neighbours
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.all_layouts_miss
#print axioms CubicTrap.HaarPentagon.LongTail110.FirstRow.transfer_cut_misses
