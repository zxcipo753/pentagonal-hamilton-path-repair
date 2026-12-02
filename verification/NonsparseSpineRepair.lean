import NonsparseRankSix
import InducedRingEdges

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Failure forces a protected physical order of the strict tail whose
block trace exhausts the intrinsic difference E(O) minus E(S). -/
theorem nonsparse_failure_spine (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∃ L z, ShieldRoot g (H.f i) T (D.f 4::L) ∧ L.Perm R ∧ L.getLast?=some z ∧
      g.block z=g.block (H.f i) ∧ (blockTrace g L).Nodup ∧
      (blockTrace g L).toFinset=O.toFinset ∧
      (edges (blockTrace g L)).toFinset=occupiedEdges g O \ occupiedEdges g S := by
  classical
  intro g P O T S nd law span rank dense bad
  obtain ⟨budget,b,inj,shield,inc,along,pair,onto⟩ := nonsparse_failure_hexagon r ord away H D center far outer K R head last nz
    nd law span rank dense bad
  choose port src dst using along
  have adjust := induced_ring_edges g S b inc (fun j=>⟨port j,src j,dst j⟩) pair onto
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  obtain ⟨L,⟨run,z,tip,bz⟩,pm,_,trace,allB,edgesB,_⟩ := rank_six_physical_spine (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad budget b inj shield
    pair port src dst inc (fun j _=>dense _ (inc j))
  rw [←adjust] at edgesB
  have nt : L≠[] := fun empty=>nz ((empty ▸ pm : [].Perm R).nil_eq).symm
  have lz : L.getLast?=some z := by
    cases L with
    | nil => exact (nt rfl).elim
    | cons a t => exact tip
  exact ⟨L,z,run,pm,lz,bz.trans shield,trace,allB,edgesB⟩

/-- An intrinsic quotient test for full repair, allowing a single
two-edge exchange and arbitrary rotations before and after it. -/
theorem nonsparse_residual_repairs (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    (∀q : List (Block p),q.Nodup → q.toFinset=O.toFinset →
      (edges q).toFinset≠occupiedEdges g O \ occupiedEdges g S) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense no
  by_contra bad
  obtain ⟨_,_,_,_,_,_,simple,cover,used⟩ := nonsparse_failure_spine r ord away H D center far outer
    K R head last nz nd law span rank dense bad
  exact no _ simple cover used

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_failure_spine
#print axioms CubicTrap.HaarPentagon.nonsparse_residual_repairs
