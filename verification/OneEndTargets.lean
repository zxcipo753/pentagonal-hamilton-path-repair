import WrongWayDistance
import FourTargetBlocks

namespace CubicTrap.HaarPentagon.TargetSwitch110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open WrongWay110
open private CubicTrap.HaarPentagon.WrongWay110.rowOK
  CubicTrap.HaarPentagon.WrongWay110.leftStates CubicTrap.HaarPentagon.WrongWay110.leftRows
  CubicTrap.HaarPentagon.WrongWay110.left_step CubicTrap.HaarPentagon.WrongWay110.left_index from WrongWayLock
open private CubicTrap.HaarPentagon.WrongWay110.states CubicTrap.HaarPentagon.WrongWay110.rows
  CubicTrap.HaarPentagon.WrongWay110.step_cover CubicTrap.HaarPentagon.WrongWay110.step_rank from WrongWayDistance
abbrev V := Vertex 11
abbrev r : ZMod 11 := 4

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- The four blocks reached across rim neighbours of the hole and pivot,
in the order H₀,H₂,D₂,D₄ of the four-target theorem. -/
def target (j : Fin 4) : Block 11 := ![(true,1),(true,5),(true,0),(true,9)] j

theorem target_coordinates : target 0=cross r h.1 0 ∧ target 1=cross r h.1 2 ∧
    target 2=cross r d.1 2 ∧ target 3=cross r d.1 4 := by decide

abbrev Incomplete (P : List V) := ∀j : Fin 4, ∃i : Fin 5,
  ¬Uses P (target j,i) (mate r (target j,i))

private theorem right_missing (j : Fin 48) : Incomplete (CubicTrap.HaarPentagon.WrongWay110.states[j.val]!) := by
  change ∀k : Fin 4, ∃i : Fin 5, s((target k,i),mate r (target k,i))∉edges _
  revert j
  decide +kernel

private theorem left_missing (j : Fin 58) : Incomplete (CubicTrap.HaarPentagon.WrongWay110.leftStates[j.val]!) := by
  change ∀k : Fin 4, ∃i : Fin 5, s((target k,i),mate r (target k,i))∉edges _
  revert j
  decide +kernel

abbrev Fixed (P Q : List V) := Relation.ReflTransGen (fun X Y : List V =>
  Y∈rightMoves (adj r) X ∧ ¬Uses Y f (mate r f)) P Q

/-- Every protected ordering with the original left endpoint fixed
misses a matching edge in each of the four entire candidate blocks. -/
theorem fixed_left_incomplete {Q : List V} (run : Fixed CubicTrap.HaarPentagon.WrongWay110.path Q) : Incomplete Q := by
  suffices ancestry : ∃j : Fin 48, CubicTrap.HaarPentagon.WrongWay110.states[j.val]! = Q by
    obtain ⟨j,rfl⟩ := ancestry
    exact right_missing j
  induction run with
  | refl => exact ⟨0,by decide⟩
  | tail _ m ih =>
    obtain ⟨j,rfl⟩ := ih
    have c := List.all_eq_true.mp (CubicTrap.HaarPentagon.WrongWay110.step_cover j) _ m.1
    have inside := (Bool.or_eq_true_iff.mp c).resolve_left (fun x => m.2 (show s(f,mate r f)∈edges _ from of_decide_eq_true x))
    obtain ⟨k,hk,eqv⟩ := List.any_eq_true.mp inside
    exact ⟨⟨k,(CubicTrap.HaarPentagon.WrongWay110.step_rank j k hk).1⟩,of_decide_eq_true eqv⟩

/-- With the other endpoint fixed, all four candidate blocks remain
unsaturated after arbitrarily many protected rotations as well. -/
theorem fixed_right_incomplete {Q : List V} (run : Fixed CubicTrap.HaarPentagon.WrongWay110.path.reverse Q) : Incomplete Q := by
  suffices ancestry : ∃j : Fin 58, CubicTrap.HaarPentagon.WrongWay110.leftStates[j.val]! = Q by
    obtain ⟨j,rfl⟩ := ancestry
    exact left_missing j
  induction run with
  | refl => exact ⟨0,by decide⟩
  | tail _ m ih =>
    obtain ⟨j,rfl⟩ := ih
    have c := List.all_eq_true.mp (CubicTrap.HaarPentagon.WrongWay110.left_step j) _ m.1
    have inside := (Bool.or_eq_true_iff.mp c).resolve_left (fun x => m.2 (show s(f,mate r f)∈edges _ from of_decide_eq_true x))
    obtain ⟨k,hk,eqv⟩ := List.any_eq_true.mp inside
    exact ⟨⟨k,CubicTrap.HaarPentagon.WrongWay110.left_index j k hk⟩,of_decide_eq_true eqv⟩

end CubicTrap.HaarPentagon.TargetSwitch110
#print axioms CubicTrap.HaarPentagon.TargetSwitch110.fixed_left_incomplete
#print axioms CubicTrap.HaarPentagon.TargetSwitch110.fixed_right_incomplete
