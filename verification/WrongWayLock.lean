import WrongWayWitness
import ProtectedDrop
namespace CubicTrap.HaarPentagon.WrongWay110
open Posa PosaExchange SharpRepair Alternating
private abbrev r : ZMod 11 := 4
private abbrev V := Vertex 11
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Replay a spanning tree of rooted rotations. Each pair consists of the
parent's zero-based index and the number of initial entries left intact. -/
private def replay (p : List V) (code : List (Nat × Nat)) : Array (List V) :=
  code.foldl (fun a t =>
    let q := a[t.1]!
    a.push (q.take t.2 ++ (q.drop t.2).reverse)) #[p]

/-- Each row lists indices covering all possible successors which leave
the protected edge unused. The table need not be a minimal invariant. -/
private def rowOK (a : Array (List V)) (j : Nat) (row : List Nat) : Bool :=
  (rightMoves (adj r) a[j]!).all (fun q =>
    decide (s(f,mate r f)∈edges q) || row.any (fun k => decide (a[k]! = q)))

private def leftCodes : List (Nat × Nat) :=
  [(0,32), (0,94), (1,35), (2,3), (3,105), (4,77), (5,63), (6,43), (7,60), (8,94), (9,10), (10,25), (11,7), (12,22), (13,87), (14,68), (15,84), (16,65), (17,55), (18,100), (19,52), (20,97), (21,42), (22,12), (23,39), (24,47), (25,76), (26,60), (27,73), (28,8), (29,22), (30,41), (31,19), (32,38), (33,34), (34,83), (35,31), (36,22), (37,55), (38,50), (39,52), (40,32), (41,17), (42,57), (43,14), (44,11), (45,73), (46,105), (47,70), (48,38), (49,47), (51,44), (52,5), (53,2), (54,62), (55,59), (56,35)]

private def leftStates := replay path.reverse leftCodes

private def leftRows : List (List Nat) :=
  [[0,1,2],[1,0,3],[2,0,4],[3,5,1],[4,2,6],[5,3,7],[6,4,8],[7,5,9],[8,6,10],[9,7,11],[10,8,12],[11,13,9],[12,14,10],[13,11,15],[14,12,16],[15,13,17],[16,14,18],[17,15,19],[18,16,20],[19,21,17],[20,22,18],[21,19,23],[22,20,24],[23,21,25],[24,22,26],[25,23,27],[26,24,28],[27,29,25],[28,26,30],[29,27,31],[30,28,32],[31,29,33],[32,30,34],[33,31,35],[34,32,36],[35,37,33],[36,38,34],[37,35,39],[38,40,36],[39,37,41],[40,42,38],[41,39,43],[42,44,40],[43,45,41],[44,46,42],[45,43,47],[46,48,44],[47,45,49],[48,46,50],[49,47,51],[50,48],[51,52,49],[52,51,53],[53,52,54],[54,53,55],[55,56,54],[56,55,57],[57,56]]

private theorem left_step (j : Fin 58) : rowOK leftStates j (leftRows[j.val]!)=true := by
  revert j
  decide

private theorem left_index (j : Fin 58) : ∀k∈leftRows[j.val]!, k<58 := by
  revert j
  decide

private theorem left_marked (j : Fin 58) : s(b,d)∈edges (leftStates[j.val]!) := by
  revert j
  decide

/-- Keeping the right endpoint fixed, no number of rotations can remove
the other far edge while the protected matching edge stays unused. -/
theorem lock_fixed_right {Q : List V}
    (run : Relation.ReflTransGen (fun P T : List V =>
       T∈rightMoves (adj r) P ∧ ¬Uses T f (mate r f)) path.reverse Q) :
    Uses Q b d := by
  suffices reachable : ∃j : Fin 58, leftStates[j.val]! = Q by
    obtain ⟨j,rfl⟩ := reachable
    exact left_marked j
  induction run with
  | refl => exact ⟨0,by decide⟩
  | tail _ step ih =>
    obtain ⟨j,rfl⟩ := ih
    have cert := List.all_eq_true.mp (left_step j) _ step.1
    have inside := (Bool.or_eq_true_iff.mp cert).resolve_left (fun h => step.2 (show s(f,mate r f)∈edges _ from of_decide_eq_true h))
    obtain ⟨k,mem,eqv⟩ := List.any_eq_true.mp inside
    exact ⟨⟨k,left_index j k mem⟩,of_decide_eq_true eqv⟩
end CubicTrap.HaarPentagon.WrongWay110
#print axioms CubicTrap.HaarPentagon.WrongWay110.lock_fixed_right
