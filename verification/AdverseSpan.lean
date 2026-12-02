import AllAdverseRepair
import LadderCompletion

namespace CubicTrap.HaarPentagon.AllAdverse
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor

theorem adverse_spanning_of_cells (cells : AllCells) (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃m Q, Rotations (adj r) m P Q ∧ (HamiltonOrdering (adj r) (h :: Q) ∨ HamiltonOrdering (adj r) (Q ++ [h])) := by
  intro P nd law span
  obtain ⟨m,Q,z,turns,tip,edge⟩ := adverse_exposes_of_cells cells r ord H D center far outer K R head last nz nd law span
  have perm := reach_perm turns.reach
  exact ⟨m,Q,turns,complete_at_end (frame r).symm (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm law turns.reach) (fun x => perm.mem_iff.trans (span x)) tip ((frame r).symm _ _ edge)⟩

end CubicTrap.HaarPentagon.AllAdverse
#print axioms CubicTrap.HaarPentagon.AllAdverse.adverse_spanning_of_cells
