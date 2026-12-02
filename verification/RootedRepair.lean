import SwitchSharp
import PentSharpHost

namespace CubicTrap.Pentagon.RootedWitness.RootedRepair
open Posa PosaExchange SharpRepair Alternating PentagonFactor SwitchGeometry
open private CubicTrap.SwitchGeometry.root_unit from SwitchUnit
open private CubicTrap.Pentagon.layer CubicTrap.Pentagon.in_layer from FrontPentWitness
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private def pivot (i : ℕ) (p : List V) :=
  p.takeWhile (· != decode i) ++ [decode i] ++ (p.dropWhile (· != decode i) |>.drop 1).reverse

def first := pivot 13 start
def before := pivot 10 first
def after := ([22,23,13,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,21,20,28,29,19,
  18,10,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,33,32,30,31] : List ℕ).map decode
def finalOrder := pivot 41 after

theorem exact_switch :
    edges before - edges after = {s(decode 10,decode 11)}+{s(decode 21,decode 31)} ∧
    edges after - edges before = {s(decode 10,decode 18)}+{s(decode 11,decode 21)} := by decide

/-- The root 22 remains fixed for each of the three rotations and at the
exchange. The displayed two-edge change leaves its incident edge unchanged. -/
theorem prescribed_repair :
    first∈rightMoves adj start ∧ before∈rightMoves adj first ∧ before.Perm after ∧
    AtMost 2 before after ∧ after.Chain' (fun x y => adj x y=true) ∧
    finalOrder∈rightMoves adj after ∧
    [start,first,before,after,finalOrder].all (fun s => s.head?==some (decode 22))=true ∧
    finalOrder.getLast?=some (decode 1) ∧
    (finalOrder++[decode 0]).Nodup ∧ (finalOrder++[decode 0]).Chain' (fun x y => adj x y=true) ∧
    ∀ v : V, v∈finalOrder++[decode 0] := by
  have budget : AtMost 2 before after := by
    refine ⟨edges before ⊓ edges after,edges before - edges after,edges after - edges before,?_,?_,?_,?_⟩
    · decide
    · decide
    · rw [exact_switch.1]; decide
    · rw [exact_switch.2]; decide
  exact ⟨by decide,by decide,by decide,budget,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- Under arbitrarily many rooted rotations on both sides of the exchange,
a budget of one never exposes the hole at the moving end. -/
theorem one_never_repairs {p q t : List V} {z : V} (pre : Rooted adj start p)
    (pm : p.Perm q) (legal : q.Chain' (fun a b => adj a b=true))
    (same : q.head?=some (decode 22)) (cost : AtMost 1 p q)
    (post : Rooted adj q t) (last : t.getLast?=some z) : adj z (decode 0)=false := by
  obtain ⟨i,rfl⟩ := (cycle_exhaustive p).mp pre
  have nd : ∀ i : Fin 16, (cycleState i).Nodup := by decide
  have head : ∀ i : Fin 16, (cycleState i).head?=some (decode 22) := by decide
  have cert : ∀ i : Fin 16, ∀ j : Fin 2, (CubicTrap.Pentagon.layer (cycleState i) j.val).all
      (fun s => s.head? != some (decode 22) || (List.ofFn cycleState).contains s)=true := by decide
  obtain ⟨n,le,run⟩ := CubicTrap.SwitchGeometry.root_unit RootedWitness.frame.symm
    (nd i) pm cost legal (head i) same
  have test := List.all_eq_true.mp (cert i ⟨n,by omega⟩) q (CubicTrap.Pentagon.in_layer run)
  have inc : q∈List.ofFn cycleState := by simpa [same] using test
  have reachable := (cycle_exhaustive q).mpr (List.mem_ofFn.mp inc)
  exact locked (reachable.trans post) last

end CubicTrap.Pentagon.RootedWitness.RootedRepair
#print axioms CubicTrap.Pentagon.RootedWitness.RootedRepair.prescribed_repair
#print axioms CubicTrap.Pentagon.RootedWitness.RootedRepair.one_never_repairs
