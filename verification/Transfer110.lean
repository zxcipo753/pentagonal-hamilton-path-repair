import Insertion110
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open WrongWay110 TargetSwitch110
private abbrev V := Vertex 11
private abbrev r : ZMod 11 := 4
open private CubicTrap.HaarPentagon.Saturated110.vertex CubicTrap.HaarPentagon.Saturated110.step
  CubicTrap.HaarPentagon.Saturated110.checks CubicTrap.HaarPentagon.Saturated110.replay from Saturated110
open private CubicTrap.HaarPentagon.Insertion110.trace CubicTrap.HaarPentagon.Insertion110.covers
  from Insertion110
private abbrev v := CubicTrap.HaarPentagon.Saturated110.vertex
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000

def before := ([
  32, 57, 58, 59, 55, 56, 36, 37, 38, 39, 35, 95, 96, 21, 20,
  24, 23, 22, 102, 103, 104, 100, 101, 26, 25, 85, 86, 11, 10, 14,
  13, 12, 92, 93, 94, 90, 91, 16, 15, 19, 18, 17, 97, 98, 99,
  29, 28, 27, 107, 108, 109, 105, 106, 31, 30, 34, 33, 78, 79, 75,
  76, 77, 52, 53, 54, 50, 51, 71, 70, 74, 73, 72, 47, 48, 49,
  45, 46, 66, 65, 69, 68, 67, 42, 43, 44, 40, 41, 61, 62, 63,
  64, 60, 0, 4, 3, 2, 82, 83, 84, 80, 81, 6, 5, 9, 8,
  7, 87, 88, 89
] : List ℕ).map v
def afterTurn := ([
  32, 57, 58, 59, 55, 56, 36, 37, 38, 39, 35, 95, 96, 21, 20,
  24, 23, 22, 102, 103, 104, 100, 101, 26, 25, 85, 86, 11, 10, 14,
  13, 12, 92, 93, 94, 90, 91, 16, 15, 19, 89, 88, 87, 7, 8,
  9, 5, 6, 81, 80, 84, 83, 82, 2, 3, 4, 0, 60, 64, 63,
  62, 61, 41, 40, 44, 43, 42, 67, 68, 69, 65, 66, 46, 45, 49,
  48, 47, 72, 73, 74, 70, 71, 51, 50, 54, 53, 52, 77, 76, 75,
  79, 78, 33, 34, 30, 31, 106, 105, 109, 108, 107, 27, 28, 29, 99,
  98, 97, 17, 18
] : List ℕ).map v
def repaired := ([
  76, 77, 52, 53, 54, 50, 51, 71, 70, 74, 73, 72, 47, 48, 49,
  45, 46, 66, 65, 69, 68, 67, 42, 43, 44, 40, 41, 61, 62, 63,
  64, 60, 0, 4, 3, 2, 82, 83, 84, 80, 81, 6, 5, 9, 8,
  7, 87, 88, 89, 19, 18, 17, 97, 98, 99, 29, 28, 27, 107, 108,
  109, 105, 106, 31, 30, 34, 33, 78, 79, 75, 15, 16, 91, 90, 94,
  93, 92, 12, 13, 14, 10, 11, 86, 85, 25, 26, 101, 100, 104, 103,
  102, 22, 23, 24, 20, 21, 96, 95, 35, 39, 38, 37, 36, 56, 55,
  59, 58, 57, 32
] : List ℕ).map v
private def approach : List (Bool × Nat) := [(false,66),(false,105),(false,25),(false,11),(false,31),(true,56)]

/-- Six protected turns prepare a path with the root mate still on the donor
side. The seventh transfers the mate to the recipient and exposes port 18. -/
theorem transfer : GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f) ∧ Incomplete T)
    path before ∧ Rotations (adj r) 6 path before ∧
    afterTurn ∈ rightMoves (adj r) before ∧ ¬Uses afterTurn f (mate r f) ∧ Incomplete afterTurn ∧
    mate r (v 75)=v 15 ∧ before[60]?=some (v 76) ∧ before[59]?=some (v 75) ∧
    before[61]?=some (v 77) ∧ v 15 ∈ before.take 60 ∧ v 15 ∉ before.drop 61 ∧
    before[38]?=some (v 15) ∧ before[39]?=some (v 19) ∧ before[40]?=some (v 18) ∧
    before.getLast?=some (v 89) ∧ afterTurn.head?=some (v 32) ∧
    afterTurn.getLast?=some (v 18) ∧ afterTurn.reverse[20]?=some (v 76) ∧
    v 15∈afterTurn.reverse.drop 21 ∧ (v 18).1=(v 15).1 := by
  have init : CubicTrap.HaarPentagon.Saturated110.checks path approach=true := by decide +kernel
  have dst : approach.foldl CubicTrap.HaarPentagon.Saturated110.step path=before := by decide +kernel
  have past : Incomplete afterTurn := by
    change ∀j : Fin 4, ∃i : Fin 5, s((target j,i),mate r (target j,i))∉edges afterTurn
    decide +kernel
  exact ⟨dst ▸ CubicTrap.HaarPentagon.Insertion110.trace init (by decide +kernel),
    dst ▸ (CubicTrap.HaarPentagon.Saturated110.replay init).2,by decide +kernel,
    show s(f,mate r f)∉edges afterTurn by decide +kernel,past,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem joins_and_finish :
    edges afterTurn-edges repaired={s(v 75,v 76)}+{s(v 15,v 19)} ∧
    edges repaired-edges afterTurn={s(v 75,v 15)}+{s(v 18,v 19)} ∧
    afterTurn.Perm repaired ∧ AtMost 2 afterTurn repaired ∧
    ¬Uses repaired f (mate r f) ∧ repaired.head?=some (v 76) ∧
    (h::repaired).Nodup ∧ EdgeChain (adj r) (h::repaired) ∧
    ∀z : V,z∈h::repaired := by
  have cost : AtMost 2 afterTurn repaired := by
    refine ⟨edges afterTurn ⊓ edges repaired,edges afterTurn-edges repaired,edges repaired-edges afterTurn,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,cost,
    show s(f,mate r f)∉edges repaired by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- An explicit three-colour quotient hexagon avoids the four candidate
blocks, the root block and the insertion block in this order-110 example. -/
theorem surviving_hexagon :
    let T : List (Block 11) := [(false,1),(true,2),(false,9),(true,3),(false,2),(true,6)]
    T.Nodup ∧ (∀b∈T, b≠(v 75).1 ∧ b≠(v 15).1 ∧ ∀j,b≠target j) ∧
      (∀j : Fin 6, cross r (T[j.val]!) (([0,1,2,0,1,2] : List (Fin 5))[j.val]!)=T[(j+1).val]!) := by
  decide +kernel
end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.transfer
#print axioms CubicTrap.HaarPentagon.Transfer110.joins_and_finish
#print axioms CubicTrap.HaarPentagon.Transfer110.surviving_hexagon
