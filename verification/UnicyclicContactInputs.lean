import UnicyclicContactData
namespace CubicTrap.HaarPentagon.UnicyclicContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor OriginalContact110
open WrongWay110 (h f A B)
private abbrev F := frame param
private def p (i : Fin 3) (j : Fin 2) := assemble ((donors i).map vtx) ((receivers j).map vtx)
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

theorem normal_inputs (i : Fin 3) (j : Fin 2) : let P:=p i j
    P.Nodup ∧ EdgeChain G P ∧ (∀v : (Vertex 11),v∈P ↔ v≠h) ∧
    ThroughHole F WrongWay110.A P ∧ ThroughMate F WrongWay110.B P ∧
    ∀c : Fin 5,P.any (fun x=>x.2==c && decide (s(x,mate param x)∈edges P))=decide (c≠4) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · revert i j; decide +kernel
  · change (p i j).Chain' _; revert i j; decide +kernel
  · revert i j; decide +kernel
  · unfold ThroughHole Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> revert i j <;> decide +kernel
  · unfold ThroughMate MateForms.Pattern Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> revert i j <;> decide +kernel
  · revert i j; decide +kernel

theorem physical_catalogue :
    (List.ofFn (fun i => (donors i).map vtx)).Nodup ∧ (List.ofFn (fun j => (receivers j).map vtx)).Nodup ∧
    (∀i : Fin 3, ((donors i).map vtx).Perm L ∧ ((donors i).map vtx).head?=some (vtx 75) ∧
      EdgeChain fourEdge ((donors i).map vtx)) ∧
    (∀j : Fin 2, ((receivers j).map vtx).Perm R ∧ ((receivers j).map vtx).head?=some (vtx 77) ∧
      EdgeChain fourEdge ((receivers j).map vtx)) ∧
    (List.ofFn (fun k : Fin 10 => ((plan k).i,(plan k).j,(plan k).left,(plan k).q))).Nodup ∧
    (∀k : Fin 10, let s:=plan k; touch ((donors s.i).map vtx) ((receivers s.j).map vtx) s.left (vtx s.q)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; refine ⟨?_,?_,?_⟩ <;> revert i <;> decide +kernel
  · intro j; refine ⟨?_,?_,?_⟩ <;> revert j <;> decide +kernel
  · decide +kernel
  · intro k
    change _ ∧ ∃z∈_,G z _=true
    refine ⟨?_,vtx (plan k).z,?_,?_⟩ <;> revert k <;> decide +kernel

open private CubicTrap.HaarPentagon.Saturated110.step CubicTrap.HaarPentagon.Saturated110.checks
  CubicTrap.HaarPentagon.Saturated110.replay from Saturated110
private def access : List (Bool × Nat) := [(true,77),(true,74),(true,4),(true,46),(true,49),(false,63),(true,72),(false,105),(false,48),(true,84),(false,40),(true,67)]

/-- Reach the representative with two unicyclic regions from the previously
published four-colour input while the far matching edge stays absent. -/
theorem from_original :
    GuardedTurns G (fun T => ¬Uses T f (mate param f)) WrongWay110.path (p 0 0) ∧
    Rotations G 12 WrongWay110.path (p 0 0) := by
  have ok : CubicTrap.HaarPentagon.Saturated110.checks WrongWay110.path access=true := by decide +kernel
  have land : access.foldl CubicTrap.HaarPentagon.Saturated110.step WrongWay110.path=p 0 0 := by decide +kernel
  exact land ▸ CubicTrap.HaarPentagon.Saturated110.replay ok

private def fifth (i : Fin 3) (j : Fin 2) : List (Bool × Nat) :=
  match i.val with
  | 0 => if j=0 then [(true,67),(false,40),(true,84),(true,70)]
         else [(true,67),(false,19),(true,63),(true,49)]
  | 1 => [(true,25),(true,85),(true,96)]
  | _ => [(true,85),(true,96)]

/-- None of the six paths satisfies the four-colour component hypothesis:
the fifth colour is attainable with the far matching edge still absent. -/
theorem reaches_five (i : Fin 3) (j : Fin 2) : ∃Q, GuardedTurns G
    (fun T => ¬Uses T f (mate param f)) (p i j) Q ∧
    ∀c : Fin 5,Q.any (fun x=>x.2==c && decide (s(x,mate param x)∈edges Q))=true := by
  let Q:=(fifth i j).foldl CubicTrap.HaarPentagon.Saturated110.step (p i j)
  have ok : CubicTrap.HaarPentagon.Saturated110.checks (p i j) (fifth i j)=true := by
    revert i j; decide +kernel
  refine ⟨Q,(CubicTrap.HaarPentagon.Saturated110.replay ok).1,?_⟩
  dsimp only [Q]
  revert i j
  decide +kernel

end CubicTrap.HaarPentagon.UnicyclicContact110
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.normal_inputs
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.physical_catalogue
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.from_original
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.reaches_five
