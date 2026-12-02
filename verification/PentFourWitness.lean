import PentFourExit
import PentSharpHost

namespace CubicTrap.Pentagon.RootedWitness.FourPorts
open Posa PosaExchange Alternating PentEscape PentagonFactor
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def port (i : Fin 5) : V := decode (10*((7-i.val)%5)+9)

def rim : Rim adj frame.mate where
  f := ⟨port,by decide⟩
  external := by decide
  adj := by decide

private def s1 : List V := ([22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32,33] : List ℕ).map decode
private def s2 : List V := ([25,15,5,4,2,3,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13,23,22,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32,33] : List ℕ).map decode
private def s3 : List V := ([25,15,5,4,2,3,43,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42] : List ℕ).map decode
private def s4 : List V := ([25,15,5,4,2,3,43,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13,23,22,24,26,27,37,47,46,48] : List ℕ).map decode
private def s5 : List V := ([25,15,5,4,2,3,43,33,32,30,31,21,20,28,29,19,18,10,11,1,41,40,42,44,45,35,34,36,38,39,49,48,46,47,37,27,26,24,22,23,13,12,14,16,17,7,6,8,9] : List ℕ).map decode

private def initialLeg : List V := ([25,15,5,4,2,3,43,33,32,30,31,21,20,28,29] : List ℕ).map decode
private def firstInterior : List V := ([10,11,1,41,40,42,44,45,35,34,36] : List ℕ).map decode
private def secondInterior : List V := ([46,47,37,27,26,24,22,23,13,12,14,16,17,7,6] : List ℕ).map decode
private def first := excursion frame.mate (rim.f 1) firstInterior (rim.f 4)
private def second := excursion frame.mate (rim.f 3) secondInterior (rim.f 2)
def before := initialLeg++first++second
def after := initialLeg++first.reverse++second.reverse
def finished : List V := ([25,15,5,4,2,3,43,33,32,30,31,21,20,28,29,39,38,36,34,35,45,44,42,40,41,1,11,10,18,19,9,49,48,46,47,37,27,26,24,22,23,13,12,14,16,17,7,6,8] : List ℕ).map decode
theorem prepare : Rotations adj 5 start before := by
  have h0 : Rotations adj 0 start start := .start
  have h1 : Rotations adj 1 start s1 := h0.right (by decide)
  have h2 : Rotations adj 2 start s2 := by
    have m : s2.reverse ∈ rightMoves adj s1.reverse := by decide
    simpa using h1.left m
  have h3 : Rotations adj 3 start s3 := h2.right (by decide)
  have h4 : Rotations adj 4 start s4 := h3.right (by decide)
  have h5 : Rotations adj 5 start s5 := h4.right (by decide)
  rw [show before=s5 by decide]
  exact h5

/-- The old 50-vertex rooted witness reaches an explicit four-port switch.
The exact two-edge replacement preserves the matching signature; one right
rotation then exposes the prescribed omitted vertex. -/
theorem prepare_switch_finish :
    Rotations adj 5 start before ∧ before.Perm after ∧ AtMost 2 before after ∧
    ¬ AtMost 1 before after ∧ matchingEdges frame.mate before=matchingEdges frame.mate after ∧
    finished ∈ rightMoves adj after ∧ finished.getLast?=some (decode 8) ∧
    (finished++[decode 0]).Nodup ∧ (finished++[decode 0]).Chain' (fun x y => adj x y=true) ∧
    (∀ v : V, v ∈ finished++[decode 0]) := by
  have ha : initialLeg.getLast?=some (rim.f 0) := by decide
  have nd : before.Nodup := by decide
  have legal : before.Chain' (fun x y => adj x y=true) := by decide
  obtain ⟨perm,_,_,cost,sig,_⟩ := two_rim_four_exits frame rim initialLeg firstInterior secondInterior ha nd legal
  exact ⟨prepare,perm,cost,two_rim_switch_exact frame rim initialLeg firstInterior secondInterior ha,sig,
    by decide,by decide,by decide,by decide,by decide⟩

/-- List every distinct right tip attainable in one right rotation, counting
the predecessor pivot, which leaves the current ordering unchanged. -/
theorem exit_sets :
    ((rightMoves adj before).map List.getLast?).toFinset =
      {some (decode 9),some (decode 18),some (decode 48)} ∧
    ((rightMoves adj after).map List.getLast?).toFinset =
      {some (decode 49),some (decode 8),some (decode 38)} := by decide

end CubicTrap.Pentagon.RootedWitness.FourPorts
#print axioms CubicTrap.Pentagon.RootedWitness.FourPorts.prepare_switch_finish
#print axioms CubicTrap.Pentagon.RootedWitness.FourPorts.exit_sets

namespace CubicTrap.Pentagon.RootedWitness.FourPorts
open Posa PosaExchange SharpRepair

private def pivotAt (u : V) (p : List V) :=
  p.takeWhile (· != u) ++ [u] ++ ((p.dropWhile (· != u)).drop 1).reverse

private def coreMarks (p : List V) : List Bool :=
  let s := p.filter (fun v => !(neighbours (decode 0)).contains v)
  ([(11,41),(3,4),(6,9)] : List (ℕ × ℕ)).map fun (a,b) => decide (s(decode a,decode b) ∈ edges s)

/-- Through the original three pivots on the same 49-vertex path, the
projected orders first lose the 11--41 mark precisely at the last pivot. -/
theorem three_pivots_first_mark :
    let u := (pivotAt (decode 20) start.reverse).reverse
    let v := pivotAt (decode 43) u
    let w := (pivotAt (decode 11) v.reverse).reverse
    (neighbours (decode 0)).toFinset = {decode 1,decode 2,decode 8} ∧
    (neighbours (decode 1)).toFinset = {decode 0,decode 11,decode 41} ∧
    (neighbours (decode 2)).toFinset = {decode 0,decode 3,decode 4} ∧
    (neighbours (decode 8)).toFinset = {decode 0,decode 6,decode 9} ∧
    u.reverse∈rightMoves adj start.reverse ∧ v∈rightMoves adj u ∧ w.reverse∈rightMoves adj v.reverse ∧
    [start,u,v,w].map coreMarks = [[true,true,true],[true,true,true],[true,true,true],[false,true,true]] ∧
    w.head?=some (decode 1) := by decide

end CubicTrap.Pentagon.RootedWitness.FourPorts
#print axioms CubicTrap.Pentagon.RootedWitness.FourPorts.three_pivots_first_mark
