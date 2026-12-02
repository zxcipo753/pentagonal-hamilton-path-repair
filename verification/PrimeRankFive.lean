import PrimeRankFour
import PrimeRankFiveHexagon
import InducedHexagon
import CycleRankObstruction

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- Uniform structural repair through strict-tail rank five, away from the
previously certified 110-vertex case. No bound on the matching palette. -/
theorem prime_rank_five_away (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 5 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O nd law span rank
  by_contra bad
  let T := D.f 4::R
  let S := shieldBlocks g (H.f i) T
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  obtain ⟨_,hit,_,_,w,cy,len,on,induced⟩ := prime_rank_five_hexagon r ord away H D center far outer K R head last nz
    nd law span safe rank bad
  obtain ⟨b,inj,at0,inc,along,pair,_⟩ := induced_hexagon_coordinates g.quotientGraph S hit w cy len on induced
  have lower := shielding_cycle_rank_bound (n:=3) (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad b inj at0 along (fun j _ => pair j) inc
  change 6 ≤ Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O at lower
  omega

/-- All prime parameters and all palettes; rotations at either end, before
and after at most one exchange of at most two edges. -/
theorem prime_rank_five_adverse_repairs (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 5 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro g P O nd law span rank
  by_cases eleven : p=11
  · subst p
    exact AllAdverse.eleven_adverse_repairs r ord H D center far outer K R head last nz nd law span
  · exact prime_rank_five_away r ord eleven H D center far outer K R head last nz nd law span rank

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_rank_five_away
#print axioms CubicTrap.HaarPentagon.prime_rank_five_adverse_repairs
