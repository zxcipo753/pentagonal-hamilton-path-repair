import FiveColourChart30
import FiveColourChart34
import FiveColourChart40
import FiveColourChart44
import FiveColourChart50
import FiveColourChart54
import FiveColourChart90
import FiveColourChart94
import NativePhysicalCell
import PortTerminalRange
import AdverseSpan
import OneSwitchAdverse

namespace CubicTrap.HaarPentagon.AllAdverse
open DenseEleven ElevenAtlasCoverage

/-- Exhaustion of the fixed-order charts for arbitrary palette and strict-tail rank. -/
theorem all_eleven_cells : AllCells := by
  apply restricted_cells_suffice 4096
  intro r hr k hk d lo away
  rw [← NativeCell.Bridge.physical_cell]
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=9 by simpa using hr) with rfl|rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=4 by simpa using hk) with rfl|rfl
  · exact NativeCell.Cert.complete30 d lo away
  · exact NativeCell.Cert.complete34 d lo away
  · exact NativeCell.Cert.complete40 d lo away
  · exact NativeCell.Cert.complete44 d lo away
  · exact NativeCell.Cert.complete50 d lo away
  · exact NativeCell.Cert.complete54 d lo away
  · exact NativeCell.Cert.complete90 d lo away
  · exact NativeCell.Cert.complete94 d lo away

open OriginalContact110 ElevenAtlas Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor

/-- Every physical adverse order on 110 vertices exposes its hole by ordinary rotations. -/
theorem eleven_adverse_exposes (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃m,∃Q z,Rotations (adj r) m P Q ∧ IsEnd Q z ∧ adj r z h=true := adverse_exposes_of_cells all_eleven_cells r ord H D center far outer K R head last nz

/-- The same result under the rotation-and-two-edge-exchange protocol. -/
theorem eleven_adverse_repairs (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := adverse_repairs_of_cells all_eleven_cells r ord H D center far outer K R head last nz

/-- The explicit extension is a simple path containing every vertex in the graph. -/
theorem eleven_adverse_spanning (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃m Q, Rotations (adj r) m P Q ∧ (HamiltonOrdering (adj r) (h :: Q) ∨ HamiltonOrdering (adj r) (Q ++ [h])) :=
  adverse_spanning_of_cells all_eleven_cells r ord H D center far outer K R head last nz

/-- At most one change of the moving endpoint until the hole is seen or the tips are adjacent. -/
theorem eleven_adverse_one_switch (r : ZMod 11) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex 11} {i : Fin 5}
    (center : mate r (H.f 0)=h) (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2)
    (K R : List (Vertex 11)) (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1))
    (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀x,x∈P ↔ x≠h) →
    ∃ A B, Rooted (adj r) P A ∧ Rooted (adj r) A.reverse B ∧ ExposureOrClosure (adj r) h B :=
  adverse_one_switch_of_cells all_eleven_cells r ord H D center far outer K R head last nz

end CubicTrap.HaarPentagon.AllAdverse

#print axioms CubicTrap.HaarPentagon.AllAdverse.eleven_adverse_exposes
#print axioms CubicTrap.HaarPentagon.AllAdverse.eleven_adverse_repairs

#print axioms CubicTrap.HaarPentagon.AllAdverse.eleven_adverse_spanning

#print axioms CubicTrap.HaarPentagon.AllAdverse.eleven_adverse_one_switch
