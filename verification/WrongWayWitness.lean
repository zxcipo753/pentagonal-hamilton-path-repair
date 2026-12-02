import FourWitness
import FourNormal
import GateEquivalence

namespace CubicTrap.HaarPentagon.WrongWay110
open Posa PosaExchange SharpRepair Alternating PentEscape PentagonFactor
private abbrev r : ZMod 11 := 4
abbrev h := FourWitness.h
abbrev b := FourWitness.b
abbrev d := mate r b
abbrev f : Vertex 11 := ((true,4),4)
abbrev A := numberedRim r h.1 0 false
abbrev B := numberedRim r (mate r h).1 0 false
/-- Rotate the right end of the four-colour example about the first port
of its own block, preserving the near-hole traversals. -/
def path := FourWitness.four.take 63 ++ (FourWitness.four.drop 63).reverse

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem valid : path.Nodup ∧ path.Chain' (graph r).Adj ∧ (∀v,v∈path ↔ v≠h) := by
  constructor
  · decide
  constructor
  · change path.Chain' (fun x y => adj r x y=true)
    decide
  · decide

theorem normal : ThroughHole (frame r) A path ∧ ThroughMate (frame r) B path := by
  unfold ThroughHole ThroughMate MateForms.Pattern Uses IsEnd
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> intro t <;> fin_cases t <;> decide

theorem ends : path.head?=some ((false,6),4) ∧ path.getLast?=some ((true,1),1) := by decide

theorem exact_colours : ∀i : Fin 5,(∃v : Vertex 11, v.2=i ∧ Uses path v (mate r v)) ↔ i≠4 := by
  have bound : ∀v : Vertex 11, s(v,mate r v)∈edges path → v.2≠4 := by decide
  intro i
  constructor
  · rintro ⟨v,rfl,used⟩
    exact bound v used
  · intro ne
    fin_cases i
    · exact ⟨((true,1),0),rfl,show s(_,_)∈edges path by decide⟩
    · exact ⟨((true,0),1),rfl,show s(_,_)∈edges path by decide⟩
    · exact ⟨((false,7),2),rfl,show s(_,_)∈edges path by decide⟩
    · exact ⟨b,rfl,show s(_,_)∈edges path by decide⟩
    · exact (ne rfl).elim

/-- The head is a rim neighbour of d. Read towards that head, the path
meets b and then d, the opposite order from the deletion test. -/
theorem wrong_order : path.head?=some (up d) ∧ ∃l t, path=l++d::b::t := by
  refine ⟨by decide,path.take 77,path.drop 79,by decide⟩

/-- Moving the opposite end changes the order at the same near end;
rotating that near end now removes the far edge. -/
theorem two_turns : FourWitness.four∈rightMoves (adj r) path ∧
    FourWitness.three.reverse∈rightMoves (adj r) FourWitness.four.reverse ∧
    ¬Uses path f (mate r f) ∧ ¬Uses FourWitness.four f (mate r f) ∧
    ¬Uses FourWitness.three f (mate r f) ∧
    ¬Uses FourWitness.three b d := by
  change _ ∧ _ ∧ s(f,mate r f)∉edges path ∧ s(f,mate r f)∉edges FourWitness.four ∧
    s(f,mate r f)∉edges FourWitness.three ∧ s(b,d)∉edges FourWitness.three
  decide

/-- The two-turn cost for removing the far match is attained even when
every matching edge may be used in an intermediate ordering. -/
theorem no_short_drop {n : ℕ} {Q : List (Vertex 11)} (lt : n<2)
    (run : Rotations (adj r) n path Q) : Uses Q b d := by
  have right : (rightMoves (adj r) path).all (fun q => decide (s(b,d)∈edges q))=true := by decide
  have left : (rightMoves (adj r) path.reverse).all (fun q => decide (s(b,d)∈edges q.reverse))=true := by decide
  unfold Uses
  cases n with
  | zero => cases run; change s(b,d)∈edges path; decide
  | succ n =>
    have nz : n=0 := by omega
    subst n
    cases run with
    | right prev move => cases prev; exact of_decide_eq_true (List.all_eq_true.mp right _ move)
    | left prev move => cases prev; exact of_decide_eq_true (List.all_eq_true.mp left _ move)

end CubicTrap.HaarPentagon.WrongWay110
#print axioms CubicTrap.HaarPentagon.WrongWay110.normal
#print axioms CubicTrap.HaarPentagon.WrongWay110.wrong_order
#print axioms CubicTrap.HaarPentagon.WrongWay110.two_turns
#print axioms CubicTrap.HaarPentagon.WrongWay110.no_short_drop
