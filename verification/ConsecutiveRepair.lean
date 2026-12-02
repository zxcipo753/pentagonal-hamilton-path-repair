import MaskSpec
import ConsecutiveHole
import RimCenter
import HaarLocal

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor Isolated
variable {p : ℕ}

/-- A test on just two matching edges in the mate pentagon, with no
restriction on the matching colours used anywhere else in the ordering. -/
theorem two_far_edges_unused (r : ZMod p) (h : Vertex p) {P : List (Vertex p)} {i : Fin 5}
    (nd : P.Nodup) (leg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h) (centre : h.2=i+1)
    (far : ∀t : Fin 5,t=3 ∨ t=4 → ¬Uses P (atPort (mate r h).1 i t) (mate r (atPort (mate r h).1 i t))) :
    ∃n≤1, ∃Q, Rotations (adj r) n P Q ∧ IsEnd Q (mate r h) := by
  let g := frame r
  let B := ringAt r ((mate r h).1,i)
  have val (t : Fin 5) : B.f t=atPort (mate r h).1 i t := rfl
  have one : B.f 1=mate r h := Prod.ext rfl centre.symm
  have om : g.mate (B.f 1)=h := (congrArg g.mate one).trans (g.invol h)
  have present (t : Fin 5) : B.f t∈P := (sup _).mpr (fun eqv => B.external 1 t (om.trans eqv.symm))
  have outside : ∃v∈P,∀t,v≠B.f t := by
    refine ⟨g.mate (B.f 0),(sup _).mpr ?_,B.external 0⟩
    intro eqv
    have both := congrArg g.mate (eqv.trans om.symm)
    have same : B.f 0=B.f 1 := (g.invol _).symm.trans (both.trans (g.invol _))
    exact (by decide : (0:Fin 5)≠1) (B.f.injective same)
  have off (t : Fin 5) (which : t=1 ∨ t=3 ∨ t=4) : ¬Uses P (B.f t) (g.mate (B.f t)) := by
    rcases which with rfl|other
    · exact fun w => (sup _).mp (uses_mem_right w) om
    · exact far t other
  obtain ⟨n,nb,Q,rot,hit⟩ := rim_center_exposed g B nd leg present outside off
  exact ⟨n,nb,Q,rot,one ▸ hit⟩

/-- For a consecutive three-colour initial palette a neighbour of the
single omitted vertex is already exposed or is exposed by one rotation. -/
theorem consecutive_one (r : ZMod p) (h : Vertex p) {P : List (Vertex p)} {i : Fin 5}
    (nd : P.Nodup) (leg : P.Chain' (graph r).Adj) (sup : ∀v,v∈P ↔ v≠h) (palette : ConsecutiveUsed r P i) :
    ∃ n≤1, ∃ Q z, Rotations (adj r) n P Q ∧ IsEnd Q z ∧ (graph r).Adj z h := by
  by_cases a : IsEnd P (up h)
  · exact ⟨0,by decide,P,up h,.start,a,((moves r h _).mpr (.inr (.inl rfl))).symm⟩
  by_cases b : IsEnd P (down h)
  · exact ⟨0,by decide,P,down h,.start,b,((moves r h _).mpr (.inr (.inr rfl))).symm⟩
  have hc := consecutive_hole_middle r h nd leg sup palette a b
  have ban (t : Fin 5) (ht : t=3 ∨ t=4) (used : Uses P (atPort (mate r h).1 i t) (mate r (atPort (mate r h).1 i t))) : False := by
    exact (show ∀ i t : Fin 5, (t=3 ∨ t=4) → (i+t=i ∨ i+t=i+1 ∨ i+t=i+2) → False by decide) i t ht (palette _ used)
  obtain ⟨n,bound,Q,rot,tip⟩ := two_far_edges_unused r h nd leg sup hc ban
  exact ⟨n,bound,Q,mate r h,rot,tip,((moves r h _).mpr (.inl rfl)).symm⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.two_far_edges_unused
#print axioms CubicTrap.HaarPentagon.consecutive_one
