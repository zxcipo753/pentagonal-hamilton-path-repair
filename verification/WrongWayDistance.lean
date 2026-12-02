import WrongWayLock

namespace CubicTrap.HaarPentagon.WrongWay110
open Posa PosaExchange SharpRepair Alternating
open private replay rowOK from WrongWayLock
private abbrev r : ZMod 11 := 4
private abbrev V := Vertex 11

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- Retaining the single protected matching prohibition through a fixed-head run. -/
inductive ShieldRight (P : List V) : Nat → List V → Prop where
  | start : ShieldRight P 0 P
  | step {n Q S} : ShieldRight P n Q → S∈rightMoves (adj r) Q →
      ¬Uses S f (mate r f) → ShieldRight P (n+1) S

private def codes : List (Nat × Nat) :=
  [(0,66), (0,63), (1,105), (2,77), (3,25), (4,37), (5,11), (6,34), (7,31), (8,2), (9,17), (10,24), (11,67), (12,105), (14,14), (15,33), (16,61), (17,4), (18,19), (19,105), (20,26), (21,23), (22,63), (23,10), (24,73), (25,89), (26,105), (27,65), (28,1), (29,47), (30,105), (31,88), (32,85), (33,28), (34,70), (35,27), (36,66), (37,28), (38,94), (39,44), (40,41), (41,77), (42,63), (43,60), (44,97), (45,2), (46,105)]

private def states := replay path codes

private def rows : List (List Nat) :=
  [[0,1,2],[1,3,0],[2,0,4],[3,1,5],[4,2,6],[5,3,7],[6,4,8],[7,5,9],[8,6,10],[9,7,11],[10,12,8],[11,9,13],[12,14,10],[13,11],[14,12,15],[15,14,16],[16,15,17],[17,16,18],[18,17,19],[19,20,18],[20,19,21],[21,22,20],[22,21,23],[23,22,24],[24,23,25],[25,26,24],[26,27,25],[27,26,28],[28,29,27],[29,30,28],[30,31,29],[31,30,32],[32,31,33],[33,32,34],[34,35,33],[35,36,34],[36,37,35],[37,38,36],[38,39,37],[39,38,40],[40,41,39],[41,40,42],[42,41,43],[43,42,44],[44,43,45],[45,46,44],[46,47,45],[47,46]]

private def ranks : List Nat :=
  [0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40]

private def route : List Nat :=
  [0,2,4,6,8,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]


private theorem step_cover (i : Fin 48) : rowOK states i (rows[i.val]!)=true := by
  revert i
  decide

private theorem step_rank (i : Fin 48) : ∀ j∈rows[i.val]!, j<48 ∧ ranks[j]!≤ranks[i.val]!+1 := by
  revert i
  decide

private theorem early (i : Fin 48) : ranks[i.val]!<39 → s(b,d)∈edges states[i.val]! := by
  revert i
  decide

/-- With the near endpoint fixed, the far match survives the first 38
rooted rotations under the local shield, even if colour four is used
elsewhere. The ranks certify this lower bound on all allowed runs. -/
theorem lower_fixed_left {n : Nat} {Q : List V} (run : ShieldRight path n Q) (less : n<39) :
    Uses Q b d := by
  suffices ancestry : ∃i : Fin 48, states[i.val]! = Q ∧ ranks[i.val]!≤n by
    obtain ⟨i,rfl,bound⟩ := ancestry
    exact early i (by omega)
  clear less
  induction run with
  | start => exact ⟨0,by decide,by decide⟩
  | step _ mv shield ih =>
    obtain ⟨i,rfl,dist⟩ := ih
    have cert := List.all_eq_true.mp (step_cover i) _ mv
    have hit := (Bool.or_eq_true_iff.mp cert).resolve_left (fun h =>
      shield (show s(f,mate r f)∈edges _ from of_decide_eq_true h))
    obtain ⟨k,mem,eqv⟩ := List.any_eq_true.mp hit
    obtain ⟨small,le⟩ := step_rank i k mem
    exact ⟨⟨k,small⟩,of_decide_eq_true eqv,le.trans (Nat.succ_le_succ dist)⟩

private def atRoute (n : Nat) := states[route[n]!]!
private theorem trace_ok (j : Fin 39) :
    atRoute (j.val+1)∈rightMoves (adj r) (atRoute j.val) ∧
      s(f,mate r f)∉edges (atRoute (j.val+1)) := by
  revert j
  decide

private theorem trace_run (n : Nat) (up : n≤39) : ShieldRight path n (atRoute n) := by
  induction n with
  | zero => rw [show atRoute 0=path by decide]; exact .start
  | succ n ih =>
    have ok := trace_ok ⟨n,by omega⟩
    exact .step (ih (by omega)) ok.1 ok.2

/-- The lower bound of 39 with this fixed endpoint is attained. -/
theorem attain_fixed_left : ∃Q, ShieldRight path 39 Q ∧ ¬Uses Q b d :=
  ⟨atRoute 39,trace_run 39 (by decide),show s(b,d)∉edges (atRoute 39) by decide⟩

end CubicTrap.HaarPentagon.WrongWay110
#print axioms CubicTrap.HaarPentagon.WrongWay110.lower_fixed_left
#print axioms CubicTrap.HaarPentagon.WrongWay110.attain_fixed_left
