import AdversePhysical25
import PhysicalRankSixEscape
import TwentyFourBlockRepair

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- At the first occupancy allowed by the generic-prime spine bound,
all nonsparse adverse orders repair under the complete protocol. -/
theorem twenty_five_occupied_blocks_repair (r : ZMod p) (ord : orderOf r=5) (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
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
    Nat.card O=25 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense count
  by_contra bad
  obtain ⟨M⟩ := failure_physical_twenty_five r ord exc.1 H D center far outer K R head last nz
    nd law span rank dense count bad
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have hole : mate r (H.f 0)∉T := by
    rw [center]
    exact fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  have mark : mate r (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have growth := physical_rank_six_escape M ord exc far hole mark
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  exact bad (adverse_tail_contact (graph r) g (fun _ _=>Iff.rfl) H D center far outer K R head last nd law span safe growth)

/-- Combining the extremal case with shore parity gives uniform repair
through twenty-six occupied strict-tail blocks for the generic primes. -/
theorem twenty_six_occupied_blocks_repair (r : ZMod p) (ord : orderOf r=5) (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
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
    Nat.card O≤26 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro g P O T S nd law span rank dense count
  by_cases small : Nat.card O≤24
  · exact twenty_four_occupied_blocks_repair r ord exc H D center far outer K R head last nz nd law span rank dense small
  by_cases equal : Nat.card O=25
  · exact twenty_five_occupied_blocks_repair r ord exc H D center far outer K R head last nz nd law span rank dense equal
  have even : Nat.card O%2=0 := by omega
  exact nonsparse_even_occupancy_repairs r ord exc.1 H D center far outer K R head last nz nd law span rank dense even
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.twenty_five_occupied_blocks_repair
#print axioms CubicTrap.HaarPentagon.twenty_six_occupied_blocks_repair
