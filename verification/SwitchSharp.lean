import SwitchUnit
import PentRootedSharp
import FrontPentWitness

namespace CubicTrap.Pentagon.SwitchWitness
open Posa PosaExchange SharpRepair Alternating SwitchGeometry RootedWitness
open private CubicTrap.Pentagon.layer CubicTrap.Pentagon.in_layer from FrontPentWitness
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000

/-- Three rotations from the existing 49-vertex rooted witness. -/
def target : List V := ([28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,
  3,43,33,32,30,31,21,20,22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42] : List ℕ).map decode

theorem exact_delta :
    edges start - edges target = {s(decode 42,decode 43)} + {s(decode 20,decode 28)} ∧
    edges target - edges start = {s(decode 20,decode 22)} + {s(decode 3,decode 43)} := by decide

theorem cost_two : AtMost 2 start target := by
  refine ⟨edges start ⊓ edges target,edges start - edges target,edges target - edges start,?_,?_,?_,?_⟩
  · decide
  · decide
  · rw [exact_delta.1]; decide
  · rw [exact_delta.2]; decide

theorem three_steps : Rotations adj 3 start target := by
  let q := ([22,23,13,12,14,16,17,7,6,8,9,49,39,38,36,34,35,45,44,42,43,3,2,4,5,15,25,24,26,27,37,47,46,48,40,41,1,11,10,18,19,29,28,20,21,31,30,32,33] : List ℕ).map decode
  let t := ([28,29,19,18,10,11,1,41,40,48,46,47,37,27,26,24,25,15,5,4,2,3,43,42,44,45,35,34,36,38,39,49,9,8,6,7,17,16,14,12,13,23,22,20,21,31,30,32,33] : List ℕ).map decode
  have first : Rotations adj 1 start q := .right .start (by decide)
  have second : Rotations adj 2 start t := by
    have mv : t.reverse ∈ rightMoves adj q.reverse := by decide
    simpa only [List.reverse_reverse] using first.left mv
  exact second.right (by decide)

theorem three_required {n : ℕ} (h : UpTo adj n start target) : 3 ≤ n := by
  by_contra! lim
  have check : ∀ i : Fin 3, (CubicTrap.Pentagon.layer start i).all
    (fun q => q != target && q != target.reverse) = true := by decide
  have bad {q} (rot : Rotations adj n start q) : q≠target ∧ q≠target.reverse := by
    simpa using List.all_eq_true.mp (check ⟨n,lim⟩) q (CubicTrap.Pentagon.in_layer rot)
  exact h.elim (fun b => (bad b).1 rfl) (fun b => (bad b).2 rfl)

theorem ends_open :
    start.head?=some (decode 22) ∧ start.getLast?=some (decode 3) ∧
    target.head?=some (decode 28) ∧ target.getLast?=some (decode 42) ∧
    ¬ Uses start (decode 28) (decode 42) ∧ ¬ Uses target (decode 22) (decode 3) := by
  unfold Uses
  decide

end CubicTrap.Pentagon.SwitchWitness
#print axioms CubicTrap.Pentagon.SwitchWitness.three_steps
#print axioms CubicTrap.Pentagon.SwitchWitness.three_required
