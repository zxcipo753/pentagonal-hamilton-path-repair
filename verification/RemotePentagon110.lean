import Saturated110
namespace CubicTrap.HaarPentagon.Saturated110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
open private step checks replay from Saturated110

private def remoteSteps : List (Bool × Nat) := [(true,15), (false,63), (false,77), (false,37), (false,34), (false,14)]
def remoteOrder : List V := remoteSteps.foldl step WrongWay110.path
private def see : List (Bool × Nat) := [(true,107), (true,40)]

/-- The same four-colour input reaches a different saturated block, all of
whose ports and exterior mates miss the hole. Ordinary rotations repair it. -/
theorem remote_pentagon :
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f)) WrongWay110.path remoteOrder ∧
    remoteOrder.head?=some ((true,9),0) ∧ adj r ((true,9),0) h=false ∧
    remoteOrder.getLast?=some ((false,6),4) ∧
    (∀i : Fin 5, let x : V := ((false,6),i);
      Uses remoteOrder x (mate r x) ∧ adj r x h=false ∧ adj r (mate r x) h=false) ∧
    ∃Q z, GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f)) remoteOrder Q ∧
      Rotations (adj r) 2 remoteOrder Q ∧ IsEnd Q z ∧ adj r z h=true := by
  refine ⟨(replay (p:=WrongWay110.path) (ss:=remoteSteps) (by decide +kernel)).1,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · change ∀i : Fin 5, s(((false,6),i),mate r ((false,6),i))∈edges remoteOrder ∧ _ ∧ _
    decide +kernel
  · obtain ⟨reach,moves⟩ := replay (p:=remoteOrder) (ss:=see) (by decide +kernel)
    exact ⟨_,((false,0),2),reach,moves,.inl (by decide +kernel),by decide +kernel⟩
end CubicTrap.HaarPentagon.Saturated110
#print axioms CubicTrap.HaarPentagon.Saturated110.remote_pentagon
