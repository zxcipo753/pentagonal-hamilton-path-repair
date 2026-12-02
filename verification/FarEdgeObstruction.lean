import ConsecutiveRepair
import OriginalDrops

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor Isolated HoleSubdivision.HoleGraph
variable {p : ℕ}

/-- Throughout the full protocol of any failed prescribed path, at least one
of the two fixed matching edges at rim distance two from the hole's mate is
still in the current ordering. The chosen edge can vary with that ordering. -/
theorem failed_protocol_hits_far_edge (r : ZMod p) (h : Vertex p)
    {P A T Q : List (Vertex p)} (nd : P.Nodup) (sup : ∀v,v∈P ↔ v≠h)
    {k : ℕ} (fail : ¬ExchangeRepair (graph r) h k P)
    (pre : Reach (adj r) P A) (sh : A.Perm T) (budget : AtMost k A T)
    (legal : T.Chain' (graph r).Adj) (post : Reach (adj r) T Q) :
    Uses Q (up (up (mate r h))) (mate r (up (up (mate r h)))) ∨
    Uses Q (down (down (mate r h))) (mate r (down (down (mate r h)))) := by
  classical
  by_contra! omitted
  let i := h.2-1
  let portAt := atPort (mate r h).1 i
  have left : portAt 3 = up (up (mate r h)) :=
    Prod.ext rfl ((show ∀j:Fin 5,(j-1)+3=(j+1)+1 by decide) h.2)
  have right : portAt 4 = down (down (mate r h)) :=
    Prod.ext rfl ((show ∀j:Fin 5,(j-1)+4=(j-1)-1 by decide) h.2)
  have no (t : Fin 5) (atFar : t=3 ∨ t=4) : ¬Uses Q (portAt t) (mate r (portAt t)) := by
    rcases atFar with rfl|rfl
    · rw [left]; exact omitted.1
    · rw [right]; exact omitted.2
  have tp := sh.symm.trans (reach_perm pre)
  have qp := (reach_perm post).trans tp
  obtain ⟨n,_,S,steps,hit⟩ := two_far_edges_unused r h (qp.nodup_iff.mpr nd)
    (reach_path (frame r).symm legal post) (fun v => qp.mem_iff.trans (sup v))
    (by dsimp [i]; simp) no
  have success := exposure_hamilton (graph r) h (e:=adj r) (fun _ _ => Iff.rfl)
    (tp.nodup_iff.mpr nd) legal (fun v => tp.mem_iff.trans (sup v))
    ⟨S,mate r h,tailReach post steps.reach,hit,((moves r h _).mpr (.inl rfl)).symm⟩
  have eqv : edge (graph r)=adj r := by
    funext x y
    by_cases yes : (graph r).Adj x y
    · simp [edge,yes,show adj r x y=true from yes]
    · simp [edge,yes,show adj r x y=false from Bool.eq_false_iff.mpr yes]
  exact fail ⟨A,T,eqv.symm ▸ pre,sh,budget,legal,success⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.failed_protocol_hits_far_edge
