import PrimeAdverseRankBound
import AllAdverseEleven

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.Alternating.split_uses from LadderDegree
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- The two fixed rim edges through port 2 already exclude its matching edge. -/
theorem adverse_segment_shield (r : ZMod p) (D : Rim (adj r) (mate r)) (f : Vertex p)
    (edge : mate r f = D.f 2) (K R : List (Vertex p)) (last : K.getLast? = some (D.f 1))
    (nd : (K ++ D.f 2 :: D.f 3 :: D.f 4 :: R).Nodup) :
    ¬ Uses (K ++ D.f 2 :: D.f 3 :: D.f 4 :: R) f (mate r f) := by
  intro use
  rw [edge] at use
  have usedNeighbour := (CubicTrap.Alternating.split_uses K (D.f 3::D.f 4::R) (D.f 2) f nd).mp (uses_symm use)
  have other (j : Fin 5) : D.f j ≠ f := by
    intro eqv
    have same := (CubicTrap.PentagonFactor.rim_blocks (frame r) D j).trans
      (CubicTrap.PentagonFactor.rim_blocks (frame r) D 2).symm
    rw [eqv,←edge] at same
    exact (frame r).outside f same.symm
  rcases usedNeighbour with l|t
  · exact other 1 (Option.some.inj (last.symm.trans l))
  · exact other 3 (Option.some.inj t)

/-- Every adverse path with at most four independent cycles in its strict
tail repairs under the full rule, for every prime parameter. -/
theorem prime_rank_four_adverse_repairs (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 4 →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro g P O nd law span rank
  by_cases eleven : p=11
  · subst p
    exact AllAdverse.eleven_adverse_repairs r ord H D center far outer K R head last nz nd law span
  · exact prime_rank_four_away r ord eleven H D center far outer K R head last nz nd law span
      (adverse_segment_shield r D (H.f i) outer K R last nd) rank

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_rank_four_adverse_repairs
