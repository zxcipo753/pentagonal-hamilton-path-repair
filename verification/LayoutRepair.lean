import RemainingEdges
import MaskLayout
namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ} {r : ZMod p} {P : List (Vertex p)} {i : Fin 5} {h : Vertex p}

/-- Repair the exceptional endpoint block, keeping track of the exact number
of rotations. All non-reference edges of the new ordering are now localized. -/
theorem layout_normalized (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (palette : ThreeUsed r P i) (L : Layout r P h i) :
    ∃ n≤1, ∃ Q, Rotations (adj r) n P Q ∧ ∀ x y, Uses Q x y → ¬ReferenceEdge r i x y →
      s(x,y)=s((h.1,i),(h.1,i+1)) ∨ s(x,y)=s((h.1,i+3),mate r (h.1,i+3)) := by
  have isolated (X : Block p) (used : portUsed r P X (i+3)) :
      X=h.1 ∨ X=cross r h.1 (i+3) := by simpa only [L.across] using L.onlyK X used
  by_cases extra : L.D≠h.1 ∧ RimFault P i L.D
  · obtain ⟨Q,step,removed,knownRims,knownMatches⟩ := fix_arc (r:=r) nd (L.finalArc extra.1 extra.2)
    have fixed (X : Block p) (w : RimFault Q i X) : X=h.1 := by
      rcases L.faults X (knownRims X w) with h|h
      · exact h
      · exact (removed (h ▸ w)).elim
    exact ⟨1,by decide,Q,step,remaining_edges (reach_path (frame r).symm leg step.reach)
      fixed isolated knownMatches palette⟩
  · have fixed (X : Block p) (w : RimFault P i X) : X=h.1 := by
      rcases L.faults X w with hit|other
      · exact hit
      · subst X
        exact Classical.byContradiction fun dif => extra ⟨dif,w⟩
    exact ⟨0,by decide,P,.start,remaining_edges leg fixed isolated (fun _ w => w) palette⟩

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.layout_normalized
