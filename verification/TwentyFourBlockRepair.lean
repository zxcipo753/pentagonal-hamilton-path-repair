import TwentyBlockRepair
import PrimeHexagonOverlap
import FourWindowCycle
import FourRingWindow

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Away from the four exceptional primes for Haar triple sums,
every nonsparse adverse path of rank at most six with at most
twenty-four occupied blocks admits full repair. -/
theorem twenty_four_occupied_blocks_repair (r : ZMod p) (ord : orderOf r=5) (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61)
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
    Nat.card O≤24 → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense small
  by_contra bad
  have wide : 20<Nat.card O := by
    by_contra! low
    exact bad (twenty_occupied_blocks_repair r ord exc.1 H D center far outer K R head last nz nd law span rank dense low)
  obtain ⟨k,hk,b,inj,ring,v,vi,step,off,hit⟩ := failure_exterior_coordinates r ord exc.1 H D center far outer K R head last nz nd law span rank dense bad
  change k=Nat.card O at hk
  have floor : 6≤g.quotientGraph.girth := by simpa [exc.1,g] using contact_quotient_girth_floor r ord
  have flips {x y : Block p} (edge : g.quotientGraph.Adj x y) : y.1= !x.1 := by
    obtain ⟨u,src,dst⟩ := edge
    rw [←src,←dst]
    rfl
  have lb := four_window_cycle_size g.quotientGraph b inj ring (show 4≤k+1 by omega) v vi step off hit Prod.fst flips (by
    intro w wi arc avoid
    exact four_ring_window g.quotientGraph floor b inj ring w wi arc avoid
      (good_prime_no_three r ord exc b inj ring w wi arc avoid))
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.twenty_four_occupied_blocks_repair
