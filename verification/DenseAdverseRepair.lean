import DenseAdverseTransport
import DenseMaskAtlas

namespace CubicTrap.HaarPentagon.DenseEleven
open PentagonFactor Posa PosaExchange Alternating SharpRepair PentEscape
open ElevenAtlas ElevenAtlasCoverage OriginalContact110

theorem physical_coverage : DenseCoverage := by
  intro s k L d hr hk p last hits
  exact dense_membership hr hk p last hits

/-- Every extremal five-colour adverse order has a physical repair in at most
six ordinary rotations, uniformly in the strict-tail cycle rank. -/
theorem eleven_dense_adverse_exposes (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → Dense P →
    ∃m≤6,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true :=
  adverse_exposes_of_coverage physical_coverage r ord H D center far outer K R head last nz

theorem eleven_dense_adverse_repairs (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) → Dense P →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P nd law span den
  obtain ⟨_,_,W,z,rot,tip,contact⟩ := eleven_dense_adverse_exposes r ord H D center far outer K R head last nz nd law span den
  exact eleven_endpoint_repair r h nd law span rot tip contact
end CubicTrap.HaarPentagon.DenseEleven

#print axioms CubicTrap.HaarPentagon.DenseEleven.eleven_dense_adverse_exposes
#print axioms CubicTrap.HaarPentagon.DenseEleven.eleven_dense_adverse_repairs
