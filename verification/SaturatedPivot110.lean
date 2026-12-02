import Saturated110
import NormalArm
namespace CubicTrap.HaarPentagon.Saturated110.PivotRepair
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private CubicTrap.HaarPentagon.Saturated110.step CubicTrap.HaarPentagon.Saturated110.vertex
  CubicTrap.HaarPentagon.Saturated110.replay from Saturated110

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
private def approach : List (Bool × Nat) := [(true,77), (false,12), (true,46), (false,74), (true,104), (true,39), (true,19), (true,33), (false,5), (false,40), (false,97), (false,22), (true,62), (true,26)]
def source := ([
    51, 71, 70, 74, 73, 72, 47, 48, 49, 45, 46, 66, 65, 69, 68, 67,
    42, 43, 88, 87, 7, 8, 9, 5, 6, 81, 80, 20, 21, 96, 95, 99,
    98, 97, 17, 18, 63, 64, 60, 0, 4, 3, 2, 82, 83, 84, 14, 10,
    11, 86, 85, 89, 19, 15, 16, 91, 90, 30, 34, 33, 78, 79, 75, 76,
    77, 52, 53, 54, 50, 55, 56, 36, 35, 39, 38, 37, 62, 61, 41, 40,
    44, 59, 58, 13, 12, 92, 93, 94, 24, 23, 22, 102, 103, 104, 100, 101,
    26, 25, 29, 28, 27, 107, 108, 109, 105, 106, 31, 32, 57
  ] : List Nat).map CubicTrap.HaarPentagon.Saturated110.vertex
private def C (i : Fin 5) : V := ((true,0),i)
def arm := source.drop 64

/-- Reversal only specifies the reading direction for the displayed
traversal. The reached ordering itself is the reverse of source. -/
theorem approach_and_saturation :
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f)) WrongWay110.path source.reverse ∧
    Rotations (adj r) 14 WrongWay110.path source.reverse ∧
    source=(source.take 60 ++ farArc WrongWay110.B)++arm ∧
    (source.take 60).getLast?=some WrongWay110.d ∧ arm.head?=some (WrongWay110.B.f 2) ∧
    arm.getLast?=some (C 2) ∧ (∀i,Uses arm (C i) (mate r (C i))) := by
  let st := CubicTrap.HaarPentagon.Saturated110.step
  have same : approach.foldl st WrongWay110.path=source.reverse := by decide +kernel
  obtain ⟨g,m⟩ := CubicTrap.HaarPentagon.Saturated110.replay (p:=WrongWay110.path) (ss:=approach) (by decide +kernel)
  exact ⟨same ▸ g,same ▸ m,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    show ∀i, s(C i,mate r (C i))∈edges arm by decide +kernel⟩

/-- The rejoining only reverses the two excursions of the arm. -/
def swapped := source.take 70 ++ ((source.drop 70).take 12).reverse ++ (source.drop 82).reverse
def exited := CubicTrap.HaarPentagon.Saturated110.step swapped (false,83)
def dropped := CubicTrap.HaarPentagon.Saturated110.step exited (false,60)
def repaired := CubicTrap.HaarPentagon.Saturated110.step dropped (false,105)

theorem rim_exchange :
    edges source-edges swapped={s(C 0,C 1)}+{s(C 3,C 4)} ∧
    edges swapped-edges source={s(C 0,C 4)}+{s(C 1,C 2)} := by decide +kernel

theorem via_the_exterior_pivot :
    source.Perm swapped ∧ AtMost 2 source swapped ∧ EdgeChain (adj r) swapped ∧
    exited∈rightMoves (adj r) swapped ∧ exited.getLast?=some ((false,6),2) ∧
    dropped∈rightMoves (adj r) exited ∧ ¬Uses dropped WrongWay110.b WrongWay110.d ∧
    repaired∈rightMoves (adj r) dropped ∧ repaired.getLast?=some (mate r h) ∧
    (∀T∈[source,swapped,exited,dropped,repaired],¬Uses T f (mate r f)) ∧
    (repaired++[h]).Nodup ∧ EdgeChain (adj r) (repaired++[h]) ∧ ∀v : V,v∈repaired++[h] := by
  have cost : AtMost 2 source swapped := by
    refine ⟨edges source ⊓ edges swapped,edges source-edges swapped,edges swapped-edges source,
      by decide +kernel,by decide +kernel,?_,?_⟩
    · rw [rim_exchange.1]; decide
    · rw [rim_exchange.2]; decide
  exact ⟨by decide +kernel,cost,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    show s(WrongWay110.b,WrongWay110.d)∉edges dropped by decide +kernel,by decide +kernel,by decide +kernel,
    show ∀T∈[source,swapped,exited,dropped,repaired],s(f,mate r f)∉edges T by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end CubicTrap.HaarPentagon.Saturated110.PivotRepair
#print axioms CubicTrap.HaarPentagon.Saturated110.PivotRepair.approach_and_saturation
#print axioms CubicTrap.HaarPentagon.Saturated110.PivotRepair.via_the_exterior_pivot
