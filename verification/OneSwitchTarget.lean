import OneEndTargets
import Saturated110
namespace CubicTrap.HaarPentagon.TargetSwitch110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
private def turn (q : List V) (n : Nat) := q.take n ++ (q.drop n).reverse

private def checkRight (q : List V) : List Nat → Bool
  | [] => true
  | n::ns =>
    let t := turn q n
    (rightMoves (adj r) q).contains t && decide (s(f,mate r f)∉edges t) && checkRight t ns

private theorem checked (q : List V) (ns : List Nat) (yes : checkRight q ns=true) :
    ShieldRight q ns.length (ns.foldl turn q) := by
  have extra {m : Nat} {P Q U : List V} {k : Nat} (a : ShieldRight P m Q) (b : ShieldRight Q k U) :
      ShieldRight P (m+k) U := by
    induction b with
    | start => exact a
    | step _ mv avoid ih => exact .step ih mv avoid
  induction ns generalizing q with
  | nil => exact .start
  | cons n ns ih =>
    simp only [checkRight,Bool.and_eq_true,decide_eq_true_eq] at yes
    have mv : turn q n∈rightMoves (adj r) q := by simpa using yes.1.1
    simpa only [List.length_cons,List.foldl_cons,Nat.add_comm 1] using
      extra (ShieldRight.step ShieldRight.start mv yes.1.2) (ih _ yes.2)

private def first : List Nat := [63, 77, 37, 34, 2, 24, 105, 14, 33, 61, 4, 19, 105, 26, 23, 63, 10, 73]
private def second : List Nat := [94, 84, 19, 16, 42, 57, 26, 105, 9]
def halfway := ([
  34, 30, 90, 94, 24, 20, 21, 96, 95, 99, 29, 25, 26, 101, 100,
  104, 103, 102, 22, 23, 68, 67, 42, 43, 44, 40, 41, 61, 60, 0,
  4, 3, 2, 82, 83, 84, 80, 81, 6, 5, 9, 8, 7, 87, 88,
  89, 85, 86, 11, 12, 13, 14, 10, 70, 74, 73, 28, 27, 107, 108,
  109, 105, 106, 31, 32, 33, 78, 79, 75, 76, 77, 52, 53, 98, 97,
  17, 18, 19, 15, 16, 91, 92, 93, 48, 47, 72, 71, 51, 50, 55,
  59, 58, 57, 56, 36, 35, 39, 38, 37, 62, 63, 64, 49, 45, 46,
  66, 65, 69, 54
] : List Nat).map CubicTrap.HaarPentagon.Saturated110.vertex
def reached := ([
  54, 69, 65, 66, 46, 45, 49, 64, 63, 18, 19, 15, 16, 17, 97,
  98, 53, 52, 77, 76, 75, 79, 78, 33, 32, 57, 58, 59, 44, 43,
  42, 67, 68, 23, 22, 102, 103, 104, 34, 30, 31, 106, 105, 109, 108,
  107, 27, 28, 73, 74, 70, 10, 14, 13, 12, 11, 86, 85, 89, 88,
  87, 7, 8, 9, 5, 6, 81, 80, 84, 83, 82, 2, 3, 4, 0,
  60, 61, 41, 40, 100, 101, 26, 25, 29, 99, 95, 96, 21, 20, 24,
  94, 90, 91, 92, 93, 48, 47, 72, 71, 51, 50, 55, 56, 36, 35,
  39, 38, 37, 62
] : List Nat).map CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev C (i : Fin 5) : V := (target 0,i)

/-- One change of moving end suffices to reach a saturated candidate block,
in the correct outside pairing for an immediate departure towards the hole. -/
theorem change_ends : ShieldRight path 18 halfway ∧ ShieldRight halfway.reverse 9 reached ∧
    reached.getLast?=some (C 2) ∧ (∀i, Uses reached (C i) (mate r (C i))) ∧
    ThroughMate (frame r) WrongWay110.B reached ∧ ThroughHole (frame r) WrongWay110.A reached := by
  have s₁ := checked path first (by decide +kernel)
  have h₁ : first.foldl turn path=halfway := by decide +kernel
  have s₂ := checked halfway.reverse second (by decide +kernel)
  have h₂ : second.foldl turn halfway.reverse=reached := by decide +kernel
  refine ⟨h₁ ▸ s₁,h₂ ▸ s₂,by decide +kernel,?_,?_,?_⟩
  · change ∀i,s(C i,mate r (C i))∈edges reached
    decide +kernel
  all_goals simp only [ThroughMate,ThroughHole,MateForms.Pattern,Uses,IsEnd]
  all_goals refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> decide +kernel

def rejoined := reached.take 8 ++ ((reached.drop 8).take 68).reverse ++ (reached.drop 76).reverse
def exposed := turn rejoined 9

/-- Absolute port labels and both changes of rim joins in H₀. -/
theorem excursions_and_joins :
    (reached.filter (fun v => v.1=target 0)).map Prod.snd = [4,3,0,1,2] ∧
    edges reached - edges rejoined={s(C 4,C 3)}+{s(C 0,C 1)} ∧
    edges rejoined - edges reached={s(C 4,C 0)}+{s(C 3,C 2)} ∧
    rejoined[8]?=some (C 0) := by decide +kernel

/-- The two joins of the two exterior excursions change. Pivoting at
absolute port zero of H₀ then exposes the rim neighbour (L₀,0). -/
theorem finish_from_target : reached.Perm rejoined ∧ AtMost 2 reached rejoined ∧
    EdgeChain (adj r) rejoined ∧ exposed∈rightMoves (adj r) rejoined ∧
    exposed.getLast?=some ((false,0),0) ∧
    (∀T∈[reached,rejoined,exposed],¬Uses T f (mate r f)) ∧
    (exposed++[h]).Nodup ∧ EdgeChain (adj r) (exposed++[h]) ∧
    ∀v : V,v∈exposed++[h] := by
  have cost : AtMost 2 reached rejoined := by
    refine ⟨edges reached ⊓ edges rejoined,edges reached-edges rejoined,edges rejoined-edges reached,
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact ⟨by decide +kernel,cost,by decide +kernel,by decide +kernel,by decide +kernel,
    show ∀T∈[reached,rejoined,exposed],s(f,mate r f)∉edges T by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩
end CubicTrap.HaarPentagon.TargetSwitch110
#print axioms CubicTrap.HaarPentagon.TargetSwitch110.change_ends
#print axioms CubicTrap.HaarPentagon.TargetSwitch110.finish_from_target

#print axioms CubicTrap.HaarPentagon.TargetSwitch110.excursions_and_joins
