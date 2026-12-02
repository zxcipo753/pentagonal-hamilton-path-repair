import OneEndTargets
import Saturated110
namespace CubicTrap.HaarPentagon.Insertion110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open WrongWay110 TargetSwitch110
private abbrev V := Vertex 11
private abbrev r : ZMod 11 := 4
open private CubicTrap.HaarPentagon.Saturated110.vertex CubicTrap.HaarPentagon.Saturated110.step
  CubicTrap.HaarPentagon.Saturated110.checks CubicTrap.HaarPentagon.Saturated110.replay from Saturated110
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000

private def approach : List (Bool × ℕ) := [(false,66),(false,105),(false,25),(false,11),(false,31),(true,35),(false,19),(true,42),(false,4),(true,67),(false,8),(true,49),(true,23),(false,8),(true,101),(true,43),(true,63),(true,60)]
def reached := ([
  17, 18, 63, 62, 61, 41, 42, 67, 68, 69, 65, 66, 46, 45,
  49, 64, 60, 0, 4, 3, 2, 82, 83, 84, 80, 81, 6, 5,
  9, 8, 7, 87, 88, 43, 44, 40, 100, 101, 26, 25, 29, 28,
  27, 107, 108, 109, 105, 106, 31, 30, 34, 104, 103, 102, 22, 23,
  24, 20, 21, 96, 97, 98, 99, 95, 35, 39, 38, 37, 36, 56,
  55, 59, 58, 57, 32, 33, 78, 79, 75, 76, 77, 52, 53, 54,
  50, 51, 71, 70, 74, 73, 72, 47, 48, 93, 94, 90, 91, 16,
  15, 19, 89, 85, 86, 11, 10, 14, 13, 12, 92
] : List ℕ).map CubicTrap.HaarPentagon.Saturated110.vertex
def repaired := ([
  76, 77, 52, 53, 54, 50, 51, 71, 70, 74, 73, 72, 47, 48,
  93, 94, 90, 91, 16, 17, 18, 63, 62, 61, 41, 42, 67, 68,
  69, 65, 66, 46, 45, 49, 64, 60, 0, 4, 3, 2, 82, 83,
  84, 80, 81, 6, 5, 9, 8, 7, 87, 88, 43, 44, 40, 100,
  101, 26, 25, 29, 28, 27, 107, 108, 109, 105, 106, 31, 30, 34,
  104, 103, 102, 22, 23, 24, 20, 21, 96, 97, 98, 99, 95, 35,
  39, 38, 37, 36, 56, 55, 59, 58, 57, 32, 33, 78, 79, 75,
  15, 19, 89, 85, 86, 11, 10, 14, 13, 12, 92
] : List ℕ).map CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev v := CubicTrap.HaarPentagon.Saturated110.vertex
private def incompleteB (P : List V) : Bool :=
  (List.finRange 4).all fun j => (List.finRange 5).any fun i =>
    decide (s((target j,i),mate r (target j,i)) ∉ edges P)
private theorem spec (P : List V) (ok : incompleteB P=true) : Incomplete P := by
  intro j
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _))
  exact ⟨i,show s((target j,i),mate r (target j,i))∉edges P from of_decide_eq_true h⟩

private def covers (P : List V) : List (Bool × ℕ) → Bool
  | [] => true
  | s::l => incompleteB (CubicTrap.HaarPentagon.Saturated110.step P s) &&
    covers (CubicTrap.HaarPentagon.Saturated110.step P s) l

private theorem trace {P : List V} {ss : List (Bool × ℕ)}
    (ok : CubicTrap.HaarPentagon.Saturated110.checks P ss=true) (miss : covers P ss=true) :
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f) ∧ Incomplete T) P
      (ss.foldl CubicTrap.HaarPentagon.Saturated110.step P) := by
  induction ss generalizing P with
  | nil => exact .refl
  | cons s l ih =>
    simp only [CubicTrap.HaarPentagon.Saturated110.checks,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [covers,Bool.and_eq_true] at miss
    have m : EndTurn (adj r) P (CubicTrap.HaarPentagon.Saturated110.step P s) := by
      cases v : s.1 with
      | false => exact .inl (by simpa [v] using ok.1.1)
      | true => exact .inr (by simpa [v] using ok.1.1)
    exact (Relation.ReflTransGen.single ⟨m,ok.1.2,spec _ miss.1⟩).trans (ih ok.2 miss.2)

/-- This trace keeps every candidate incomplete while moving the donor tip
into the block of B₀'s matching partner. -/
theorem bypass : Incomplete path ∧
    GuardedTurns (adj r) (fun T => ¬Uses T f (mate r f) ∧ Incomplete T) path reached ∧
    Rotations (adj r) 18 path reached := by
  have checked : CubicTrap.HaarPentagon.Saturated110.checks path approach=true := by decide +kernel
  have arrive : approach.foldl CubicTrap.HaarPentagon.Saturated110.step path=reached := by decide +kernel
  refine ⟨spec _ (by decide +kernel),arrive ▸ trace checked (by decide +kernel),?_⟩
  exact arrive ▸ (CubicTrap.HaarPentagon.Saturated110.replay checked).2

theorem partner_location : reached.head?=some (v 17) ∧
    reached[78]?=some (v 75) ∧ reached[79]?=some (v 76) ∧ reached[80]?=some (v 77) ∧
    mate r (v 75)=v 15 ∧ v 15∈reached.drop 80 ∧
    (v 17).1=(v 15).1 ∧ (∀j : Fin 4, (v 17).1≠target j) := by decide +kernel

theorem joins_and_finish :
    edges reached-edges repaired={s(v 75,v 76)}+{s(v 15,v 16)} ∧
    edges repaired-edges reached={s(v 75,v 15)}+{s(v 17,v 16)} ∧
    reached.Perm repaired ∧ AtMost 2 reached repaired ∧
    ¬Uses repaired f (mate r f) ∧ repaired.head?=some (v 76) ∧
    (h::repaired).Nodup ∧ EdgeChain (adj r) (h::repaired) ∧
    ∀z : V,z∈h::repaired := by
  have cost : AtMost 2 reached repaired := by
    refine ⟨edges reached ⊓ edges repaired,edges reached-edges repaired,edges repaired-edges reached,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,cost,
    show s(f,mate r f)∉edges repaired by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
end CubicTrap.HaarPentagon.Insertion110
#print axioms CubicTrap.HaarPentagon.Insertion110.bypass
#print axioms CubicTrap.HaarPentagon.Insertion110.joins_and_finish
