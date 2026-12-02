import HaarFamily

namespace CubicTrap.HaarPentagon.SharpQuotient71

/-- A simple hexagon and an exterior 26-cycle in the actual order-142
Haar quotient. Coordinates start at the third vertex of the hexagon. -/
def ring (j : Fin 6) : Block 71 :=
  (decide (j.val%2=1),(![0,5,4,61,56,57] : Fin 6 → ZMod 71) j)

def exterior (t : Fin 26) : Block 71 :=
  (decide (t.val%2=1),(![4,29,24,25,0,54,53,39,56,42,37,38,52,57,32,37,36,61,7,8,22,5,19,24,23,9] : Fin 26 → ZMod 71) t)

def ringColour : Fin 6 → Fin 5 := ![1,0,4,1,0,4]
def gapColour : Fin 26 → Fin 5 := ![2,1,0,2,3,0,4,3,4,1,0,4,1,2,1,0,2,3,0,4,3,4,1,0,4,1]
def atSite : Fin 6 → Fin 26 := ![4,21,0,17,8,13]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 18000000 in
theorem extremal_quotient :
    orderOf (5 : ZMod 71)=5 ∧ Function.Injective ring ∧ Function.Injective exterior ∧
    (∀j,cross (5 : ZMod 71) (ring j) (ringColour j)=ring (j+1)) ∧
    (∀t,cross (5 : ZMod 71) (exterior t) (gapColour t)=exterior (t+1)) ∧
    (∀j,exterior (atSite j)=ring j) ∧
    (∀t u : Fin 26,t≠5 → u≠5 → ((∃c : Fin 5,cross (5 : ZMod 71) (exterior t) c=exterior u) ↔
      (t+1=u ∨ u+1=t ∨ ∃j : Fin 6, (t=atSite j ∧ u=atSite (j+1)) ∨ (u=atSite j ∧ t=atSite (j+1))))) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨orderOf_eq_prime (by decide) (by decide),?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end CubicTrap.HaarPentagon.SharpQuotient71
#print axioms CubicTrap.HaarPentagon.SharpQuotient71.extremal_quotient
