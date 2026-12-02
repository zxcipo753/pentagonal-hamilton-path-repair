import NativePropagationBridge
import NativeLeafBridge
namespace NativeCell.Bridge
open CubicTrap.HaarPentagon.DenseEleven CubicTrap.HaarPentagon CubicTrap.HaarPentagon.ElevenAtlasCoverage
open CubicTrap.PackedTurns
open private CubicTrap.HaarPentagon.DenseEleven.walkAll CubicTrap.HaarPentagon.DenseEleven.movesAt from AllPortWalk
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

theorem physical_cell (r k d fuel : Nat) :
  NativeCell.cell r k d fuel 1 =
    CubicTrap.HaarPentagon.DenseEleven.allCellCheck r k d fuel := by
  unfold NativeCell.cell CubicTrap.HaarPentagon.DenseEleven.allCellCheck
  rw [domain_equal]
  simp only [same_hole,same_rim,same_init,same_near,same_trans,same_edge,same_near_get,same_table,
    same_test,same_goal,same_leaf,show (1:Nat)≠0 by decide,if_false]
  rfl

end NativeCell.Bridge
#print axioms NativeCell.Bridge.physical_cell
