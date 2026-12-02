import FrontPentWitness
import LadderCompletion

namespace CubicTrap.Pentagon
open Posa Alternating PosaExchange SharpRepair
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

private def firstRotation := ([14,15,5,45,44,46,47,7,17,16,18,19,9,8,6,4,2,3,13,12,10,11,1,41,31,21,20,22,24,25,35,34,32,30,38,36,37,27,26,28,29,39,49,48,40,42,43,33,23] : List ℕ).map decode
private def exchanged := ([2,4,6,8,9,19,18,16,17,7,47,46,44,45,5,15,14,12,10,11,1,41,31,21,20,22,24,25,35,34,32,30,38,36,37,27,26,28,29,39,49,48,40,42,43,33,23,13,3] : List ℕ).map decode

/-- A right rotation followed by a simultaneous exchange of two edges
exposes the hole at the left end of the resulting ordering. -/
theorem exchange_repair : ∃ p q, Rotations adj 1 seed p ∧ p.Perm q ∧
    AtMost 2 p q ∧ HamiltonOrdering adj (hole :: q) := by
  refine ⟨firstRotation,exchanged,.right .start (by decide),by decide,?_,?_,?_,?_⟩
  · let d : Multiset (Sym2 V) := {s(decode 2,decode 3),s(decode 12,decode 13)}
    let a : Multiset (Sym2 V) := {s(decode 12,decode 14),s(decode 13,decode 23)}
    exact ⟨edges firstRotation - d,d,a,by decide,by decide,by decide,by decide⟩
  · decide
  · decide
  · decide

end CubicTrap.Pentagon
#print axioms CubicTrap.Pentagon.exchange_repair
