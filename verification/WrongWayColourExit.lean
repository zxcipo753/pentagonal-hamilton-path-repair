import WrongWayLock

namespace CubicTrap.HaarPentagon.WrongWay110
open Posa PosaExchange SharpRepair Alternating
open private replay from WrongWayLock
private abbrev r : ZMod 11 := 4
private abbrev V := Vertex 11
abbrev firstBarrier : V := ((true,1),4)
abbrev secondBarrier : V := ((true,8),4)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The complete invariant when both indicated matching edges are disallowed. -/
private def candidates := replay path [(0,66),(0,63),(1,105),(3,25)]
private def rows : List (List Nat) := [[0,1,2],[1,3,0],[2,0],[3,1,4],[4,3]]

private theorem closed (i : Fin 5) : (rightMoves (adj r) candidates[i.val]!).all (fun q =>
    decide (s(firstBarrier,mate r firstBarrier)∈edges q) ||
    decide (s(secondBarrier,mate r secondBarrier)∈edges q) ||
    (rows[i.val]!).any (fun k => decide (candidates[k]! = q)))=true := by
  revert i
  decide

/-- With the endpoint adjacent to d held fixed, any successful deletion
must first use one of two specific colour-four matching edges elsewhere.
No restriction at any other edge is required for this obstruction. -/
theorem two_other_edges_lock {Q : List V}
    (run : Relation.ReflTransGen (fun P T : List V => T∈rightMoves (adj r) P ∧
       ¬Uses T firstBarrier (mate r firstBarrier) ∧ ¬Uses T secondBarrier (mate r secondBarrier)) path Q) :
    Uses Q b d := by
  have bound : ∀ i : Fin 5, ∀ j∈rows[i.val]!, j<5 := by decide
  have mark : ∀ i : Fin 5, s(b,d)∈edges candidates[i.val]! := by decide
  suffices witness : ∃i : Fin 5,candidates[i.val]! = Q by
    obtain ⟨i,rfl⟩ := witness
    exact mark i
  induction run with
  | refl => exact ⟨0,by decide⟩
  | tail _ step ih =>
    obtain ⟨i,rfl⟩ := ih
    have cert := List.all_eq_true.mp (closed i) _ step.1
    have check := (Bool.or_eq_true_iff.mp cert).resolve_left (fun v =>
      (Bool.or_eq_true_iff.mp v).elim
        (fun a => step.2.1 (show s(_,_)∈edges _ from of_decide_eq_true a))
        (fun a => step.2.2 (show s(_,_)∈edges _ from of_decide_eq_true a)))
    obtain ⟨k,mem,eqv⟩ := List.any_eq_true.mp check
    exact ⟨⟨k,bound i k mem⟩,of_decide_eq_true eqv⟩

end CubicTrap.HaarPentagon.WrongWay110
#print axioms CubicTrap.HaarPentagon.WrongWay110.two_other_edges_lock
