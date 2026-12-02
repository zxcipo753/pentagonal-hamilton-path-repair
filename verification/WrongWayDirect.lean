import WrongWayWitness

namespace CubicTrap.HaarPentagon.WrongWay110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
private abbrev r : ZMod 11 := 4
private abbrev V := Vertex 11
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

/-- A different repair cuts a rim edge at d and the matching edge incident
to port 0 of the punctured block. The far match bd survives both turns. -/
private def swapped := (path.take 77).reverse ++ path.drop 77
private def ready := swapped.take 15 ++ (swapped.drop 15).reverse

theorem repair_retaining_target :
    ∃ S T : List V, S.reverse∈rightMoves (adj r) path.reverse ∧ T∈rightMoves (adj r) S ∧
      Uses S b d ∧ Uses T b d ∧ ¬Uses S f (mate r f) ∧ ¬Uses T f (mate r f) ∧
      IsEnd T ((false,0),0) ∧ (graph r).Adj ((false,0),0) h ∧
      (∀i : Fin 5,(∃v : V,v.2=i ∧ Uses T v (mate r v)) ↔ i=1 ∨ i=2 ∨ i=3) := by
  refine ⟨swapped,ready,by decide,by decide,?_,?_,?_,?_,.inr (by decide),?_,?_⟩
  · change s(b,d)∈edges swapped; decide
  · change s(b,d)∈edges ready; decide
  · change s(f,mate r f)∉edges swapped; decide
  · change s(f,mate r f)∉edges ready; decide
  · change adj r _ _=true; decide
  · have allowed : ∀v : V,s(v,mate r v)∈edges ready → v.2=1 ∨ v.2=2 ∨ v.2=3 := by decide
    intro i
    constructor
    · rintro ⟨v,rfl,ed⟩
      exact allowed v ed
    · rintro (rfl|rfl|rfl)
      · exact ⟨((true,0),1),rfl,show s(_,_)∈edges ready by decide⟩
      · exact ⟨((false,7),2),rfl,show s(_,_)∈edges ready by decide⟩
      · exact ⟨b,rfl,show s(_,_)∈edges ready by decide⟩

private def sealedAtHole (q : List V) := !(q.head?.any (fun z => adj r z h) || q.getLast?.any (fun z => adj r z h))
private theorem nohit_of {q : List V} (ev : sealedAtHole q=true) :
    ∀ v, IsEnd q v → ¬(graph r).Adj v h := by
  intro v tip hit
  have adjv : adj r v h=true := hit
  rcases tip with hd|tl
  · simp [sealedAtHole,hd,adjv] at ev
  · simp [sealedAtHole,tl,adjv] at ev

theorem no_short_exposure {n : Nat} {Q : List V} (short : n<2) (run : Rotations (adj r) n path Q) :
    ∀v,IsEnd Q v → ¬(graph r).Adj v h := by
  have right : (rightMoves (adj r) path).all sealedAtHole=true := by decide
  have left : (rightMoves (adj r) path.reverse).all (fun q => sealedAtHole q.reverse)=true := by decide
  cases n with
  | zero => cases run; exact nohit_of (by decide)
  | succ n =>
    have nz : n=0 := by omega
    subst n
    cases run with
    | right prev mv => cases prev; exact nohit_of (List.all_eq_true.mp right _ mv)
    | left prev mv => cases prev; exact nohit_of (List.all_eq_true.mp left _ mv)

end CubicTrap.HaarPentagon.WrongWay110
#print axioms CubicTrap.HaarPentagon.WrongWay110.repair_retaining_target
#print axioms CubicTrap.HaarPentagon.WrongWay110.no_short_exposure
