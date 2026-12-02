import NativeCell
import PortRepairCells
namespace NativeCell.Bridge
open CubicTrap CubicTrap.HaarPentagon
open private CubicTrap.HaarPentagon.DenseEleven.walkAll CubicTrap.HaarPentagon.DenseEleven.movesAt from AllPortWalk
open private CubicTrap.PackedTurns.choose from PackedPhaseSearch
set_option maxRecDepth 2500
set_option maxHeartbeats 80000

theorem same_step : NativeCell.step=ElevenAtlasCoverage.step := rfl
theorem same_hole : NativeCell.hole=ElevenAtlasCoverage.hole := rfl
theorem same_rim : NativeCell.rimTable=DenseEleven.rimTable := rfl
private theorem mask_eq : NativeCell.maskWord=DenseEleven.maskWord := by
  funext l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [NativeCell.maskWord,DenseEleven.maskWord,ih]
private theorem maskDomain_eq : NativeCell.maskDomain=DenseEleven.maskDomain := by
  funext t b
  unfold NativeCell.maskDomain DenseEleven.maskDomain
  rw [mask_eq]
theorem same_init : NativeCell.initialDomains=DenseEleven.initialDomains := by
  funext t
  unfold NativeCell.initialDomains DenseEleven.initialDomains
  rw [maskDomain_eq]
theorem same_near : NativeCell.neighbourArray=DenseEleven.neighbourArray := by
  funext r
  unfold NativeCell.neighbourArray DenseEleven.neighbourArray
  rw [same_step]
theorem same_trans : NativeCell.transitions=DenseEleven.transitions := rfl
theorem same_table : NativeCell.edgeTable=AllAdverse.edgeTable := by
  funext r
  unfold NativeCell.edgeTable AllAdverse.edgeTable
  rw [same_step]
theorem same_edge : NativeCell.tableEdge=AllAdverse.tableEdge := rfl
theorem same_near_get : NativeCell.tableNear=AllAdverse.tableNear := rfl
theorem same_goal : NativeCell.goalUsing=PackedTurns.goalUsing := rfl

private theorem same_pivot : NativeCell.pivotHot=PackedTurns.pivotHot := rfl
private theorem same_choose : NativeCell.choose=CubicTrap.PackedTurns.choose := rfl
private theorem same_locate : NativeCell.locateLabel=PackedTurns.locateLabel := rfl
private theorem phaseLoop_eq : NativeCell.phaseLoop=PackedTurns.phaseLoop := by
  funext edge near observe origin n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext prior s
    rw [NativeCell.phaseLoop,PackedTurns.phaseLoop]
    rw [same_choose,same_locate,same_pivot,ih]
    rfl
private theorem same_phase : NativeCell.phase=PackedTurns.phase := by
  funext edge near observe fuel s
  unfold NativeCell.phase PackedTurns.phase
  rw [phaseLoop_eq]
theorem same_test : NativeCell.oneSwitchTest=PackedTurns.oneSwitchTest := by
  funext edge near observe fuel s
  unfold NativeCell.oneSwitchTest PackedTurns.oneSwitchTest
  rw [same_phase]

private theorem same_pack : NativeCell.pack=PackedTurns.pack := by
  funext L
  induction L with
  | nil=> rfl
  | cons x L ih => simp only [NativeCell.pack,PackedTurns.pack,ih]
private theorem same_pair : NativeCell.pair=PackedTurns.pair := by
  funext L
  unfold NativeCell.pair PackedTurns.pair
  rw [same_pack]
private theorem same_moves : NativeCell.movesAt=CubicTrap.HaarPentagon.DenseEleven.movesAt := rfl
private theorem walk_eq : NativeCell.walkAll=CubicTrap.HaarPentagon.DenseEleven.walkAll := by
  funext ng trn words d test n
  induction n with
  | zero =>
    funext x prev rev strip
    rw [NativeCell.walkAll,CubicTrap.HaarPentagon.DenseEleven.walkAll,same_pair]
  | succ n ih =>
    funext x prev rev strip
    rw [NativeCell.walkAll,CubicTrap.HaarPentagon.DenseEleven.walkAll,same_moves,ih]
theorem same_leaf : NativeCell.allLeaf=DenseEleven.allLeaf := by
  funext ng trn words d test
  rw [NativeCell.allLeaf,DenseEleven.allLeaf,walk_eq]
end NativeCell.Bridge
