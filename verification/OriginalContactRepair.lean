import OriginalContactOrders
import OriginalContactTargets
import ContactMeetingWitness

namespace CubicTrap.HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open Transfer110 (firstArm secondArm)
open WrongWay110 (h f)
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

/-- Exactly fifteen distinct rooted physical orders qualify. Concatenating
the recipient gives a punctured graph path using precisely colours 0--3. -/
theorem original_catalogue :
    (List.ofFn donor).Nodup ∧
    (∀ i : Fin 15, (donor i).Perm firstArm ∧ (donor i).head?=some (vtx 75) ∧
        EdgeChain fourEdge (donor i) ∧
        (∀c : Fin 5, (donor i++recipient++[vtx 76]).any (fun v => v.2==c &&
          decide (s(v,mate param v)∈edges (assemble (donor i) recipient)))=decide (c≠4))) ∧
    recipient=secondArm ∧ recipient.head?=some (vtx 77) ∧ EdgeChain G recipient ∧
    (List.ofFn (fun j : Fin 32 => ((route j).donor,(route j).left,(route j).pivot))).Nodup ∧
    (∀j : Fin 32, touch (donor (route j).donor) recipient (route j).left (vtx (route j).pivot)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · intro i
    refine ⟨?_,?_,?_,?_⟩ <;> revert i <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j
    change _ ∧ ∃z∈_, G z _=true
    refine ⟨?_,?_⟩
    · revert j; decide +kernel
    · let z:=((tipArm (donor (route j).donor) recipient (route j).left).getLast?).getD h
      refine ⟨z,?_,?_⟩ <;> dsimp only [z] <;> revert j <;> decide +kernel

/-- The first transition uses the user's selected cross-arm edge. Every
subsequent turn preserves that edge and avoids 79--9. Either prescribed
hole-facing block can be reached, and a direct repair is also available. -/
theorem every_original_contact {U W : List V} (pu : U.Perm firstArm) (pr : W.Perm secondArm)
    (hu : U.head?=some (vtx 75)) (hr : W.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lr : EdgeChain G W)
    {left : Bool} {q : V} (hit : touch U W left q) :
    LockedRepair U W left q ∧ ∀two, LockedMeeting U W left q two := by
  obtain ⟨⟨i,rfl⟩,rfl⟩:=original_orders pu pr hu hr lu lr
  obtain ⟨j,hi,hl,hq⟩:=lookup (i:=i) hit
  cases hi
  cases hl
  cases hq
  exact ⟨replay_contact j,meeting_route j⟩

end CubicTrap.HaarPentagon.OriginalContact110
#print axioms CubicTrap.HaarPentagon.OriginalContact110.original_catalogue
#print axioms CubicTrap.HaarPentagon.OriginalContact110.every_original_contact
