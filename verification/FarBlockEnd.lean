import Directional
import ConsecutiveRepair

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ}

/-- When neither far matching edge is used, the current ordering already
has an endpoint in the block containing the partner of the missing vertex. -/
theorem far_block_end (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h)
    (nof : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (nog : ¬Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    ∃v, IsEnd P v ∧ v.1=(mate r h).1 := by
  let F := frame r
  let B := ringAt r ((mate r h).1,h.2-1)
  have val (t : Fin 5) : B.f t=partnerPort r h (h.2-1+t) := rfl
  have one : B.f 1=mate r h := Prod.ext rfl (sub_add_cancel h.2 1)
  have om : F.mate (B.f 1)=h := (congrArg F.mate one).trans (F.invol h)
  have present (t) : B.f t∈P := (sup _).mpr (fun eqv => B.external 1 t (om.trans eqv.symm))
  have outside : ∃v∈P,∀t,v≠B.f t := by
    refine ⟨F.mate (B.f 0),(sup _).mpr ?_,B.external 0⟩
    intro eqv
    have both := congrArg F.mate (eqv.trans om.symm)
    have same : B.f 0=B.f 1 := (F.invol _).symm.trans (both.trans (F.invol _))
    exact (by decide : (0:Fin 5)≠1) (B.f.injective same)
  have bits : ∀ j f g t : Fin 5, FarPair j f g → (t=3 ∨ t=4) → j-1+t=f ∨ j-1+t=g := by
    unfold FarPair
    decide
  have off (t : Fin 5) (ht : t=1 ∨ t=3 ∨ t=4) : ¬Uses P (B.f t) (F.mate (B.f t)) := by
    rcases ht with rfl|remote
    · exact fun u => (sup _).mp (uses_mem_right u) om
    · rcases bits _ _ _ _ far remote with eqv|eqv
      · simpa only [val,eqv] using nof
      · simpa only [val,eqv] using nog
  by_cases tip : IsEnd P (B.f 1)
  · exact ⟨_,tip,rfl⟩
  rcases far_tip_dichotomy F B nd lg present outside tip off with ⟨e3,_⟩|⟨e4,_⟩
  · exact ⟨_,e3,rfl⟩
  · exact ⟨_,e4,rfl⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.far_block_end
