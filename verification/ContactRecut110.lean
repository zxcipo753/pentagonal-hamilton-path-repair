import ContactMeetingWitness
import OriginalContactReplay

namespace CubicTrap.HaarPentagon.OriginalContact110.Recut

open Posa PosaExchange Alternating SharpRepair PentagonFactor PentagonFactor.ContactMeeting RootMoves PentEscape
open Transfer110 (firstCycle secondCycle targets)
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.Transfer110.realized from TransferSupport110
open private CubicTrap.HaarPentagon.OriginalContact110.ct CubicTrap.HaarPentagon.OriginalContact110.verifies
  CubicTrap.HaarPentagon.OriginalContact110.replay from OriginalContactReplay

private abbrev F := frame param
private abbrev K := withoutEdge G f (mate param f)
private def schedule : List (Bool × Nat) :=
  [(false,77),(false,12),(true,85),(true,101),(true,21),(false,28)]
private def finish : List (Bool × Nat) := [(false,77),(true,107)]
def initial := CubicTrap.HaarPentagon.OriginalContact110.ct (route 14)
def path := schedule.foldl step initial
def left := (path.take 61).reverse
def right := path.drop 62
def final := finish.foldl step path

set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

/-- After the original 61--60 contact, six locked turns permit a recut
at the neighbour 0 of the hole. The recut retains two residual squares. -/
theorem recut_cycles :
    LockedSteps (vtx 61) (vtx 60) 6 initial path ∧
    path=left.reverse++(vtx 0::right) ∧
    left.head?=some (vtx 4) ∧ right.head?=some (vtx 60) ∧
    ¬(F.quotientGraph.induce (denseComplement F left (vtx 4) (↑targets))).IsAcyclic ∧
    ¬(F.quotientGraph.induce (denseComplement F right (vtx 60) (↑targets))).IsAcyclic := by
  refine ⟨CubicTrap.HaarPentagon.OriginalContact110.replay _ _ initial schedule (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · exact CubicTrap.HaarPentagon.Transfer110.realized left _ firstCycle ![2,0,2,3]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact CubicTrap.HaarPentagon.Transfer110.realized right _ secondCycle ![1,4,1,2]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def leftState (i : Fin 5) :=
  let pivots : List Nat := [19,85,87,8]
  (pivots.take i.val).foldl (fun A p=>commit A false (vtx p)) left

private def nbr (i : Fin 5) : List (Fin 5) := ![[0,1],[0,1,2],[1,2,3],[2,3,4],[3,4]] i

/-- The five possible independently prepared left tips are all outside
the target. Hence new reachability here genuinely uses an exterior contact. -/
theorem no_left_visit {U : List V} {z : V} (run : Rooted K left U) (tip : U.getLast?=some z) :
    z.1≠(true,1) := by
  have rows : ∃i, U=leftState i := by
    clear tip
    induction run with
    | refl => exact ⟨0,rfl⟩
    | tail _ mv ih =>
      obtain ⟨i,eqv⟩:=ih
      rw [eqv] at mv
      have checked : ∀i, (rightMoves K (leftState i)).toFinset=((nbr i).map leftState).toFinset := by decide +kernel
      obtain ⟨j,_,hj⟩:=List.mem_map.mp (List.mem_toFinset.mp ((checked i) ▸ List.mem_toFinset.mpr mv))
      exact ⟨j,hj.symm⟩
  obtain ⟨i,rfl⟩:=rows
  have check : ∀i, (leftState i).getLast?.all (fun tip=>decide (tip.1≠(true,1)))=true := by decide +kernel
  simpa only [tip,Option.all_some,decide_eq_true_eq] using check i

/-- The left tip 18 has an allowed matching chord into the right arm at
63. Turning the right arm at 49 exposes 64. The whole-path turn at 63
then exposes 62 on the left. Both are in the block across port 0. -/
theorem recut_meeting :
    left.getLast?=some (vtx 18) ∧ mate param (vtx 18)=vtx 63 ∧ vtx 63∈right ∧ vtx 63∉left ∧
    K (vtx 18) (vtx 63)=true ∧
    (∃V', V'∈rightMoves K right ∧ V'.getLast?=some (vtx 64)) ∧
    LockedSteps (vtx 61) (vtx 60) 2 path final ∧
    final.head?=some (vtx 62) ∧ final.getLast?=some (vtx 64) ∧
    (vtx 62).1=(vtx 60).1 ∧ (vtx 64).1=(vtx 60).1 ∧ G (mate param (vtx 60)) h=true := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ⟨commit right false (vtx 49),by decide +kernel,by decide +kernel⟩,
    CubicTrap.HaarPentagon.OriginalContact110.replay _ _ path finish (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end CubicTrap.HaarPentagon.OriginalContact110.Recut
#print axioms CubicTrap.HaarPentagon.OriginalContact110.Recut.recut_cycles
#print axioms CubicTrap.HaarPentagon.OriginalContact110.Recut.no_left_visit
#print axioms CubicTrap.HaarPentagon.OriginalContact110.Recut.recut_meeting
