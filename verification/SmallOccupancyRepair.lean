import HexagonSpacing

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- The hexagon cannot persist if the strict tail occupies at most
sixteen blocks. Successive hexagon visits require two exterior blocks. -/
theorem nonsparse_small_occupancy_repairs (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    Nat.card O≤16 → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense small
  by_contra bad
  obtain ⟨_,b,inj,shield,inc,along,_,onto⟩ := nonsparse_failure_hexagon r ord away H D center far outer K R head last nz
    nd law span rank dense bad
  obtain ⟨L,_,_,_,_,_,simple,cover,used⟩ := nonsparse_failure_spine r ord away H D center far outer K R head last nz
    nd law span rank dense bad
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  obtain ⟨into,_,_⟩ := adverse_weight_budget_general 5 (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad (show Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+5 by omega)
  have floor : 6≤g.quotientGraph.girth := by simpa [away,g] using contact_quotient_girth_floor r ord
  have enough := six_spaced_blocks g O S b inj inc onto (fun j=>into (inc j)) along floor (blockTrace g L) simple cover used
  have even : Nat.card O%2=0 := by omega
  exact bad (nonsparse_even_occupancy_repairs r ord away H D center far outer K R head last nz nd law span rank dense even)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_small_occupancy_repairs
