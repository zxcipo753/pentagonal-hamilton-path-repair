import FirstContactQuotientDistance
import AdverseTailRank

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ} [Fact p.Prime]

/-- In the order-five prime Haar family a tail of cycle rank at most one
repairs at the square-supporting prime. Away from that prime, rank at
most two suffices. The length of the strict tail is arbitrary. -/
theorem prime_adverse_tail_repairs (r : ZMod p) (ord : orderOf r=5)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy (frame r) R
    let A := (frame r).quotientGraph.induce O
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (mate r (H.f i)) →
    Nat.card A.edgeSet+1-Nat.card O ≤ (if p=11 then 1 else 2) →
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  intro P O A nd law span safe budget
  apply adverse_tail_budget_repairs (graph r) (frame r) (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe
  change Nat.card A.edgeSet+1-Nat.card O < max (frame r).quotientGraph.girth A.girth / 2
  have floor := contact_quotient_girth_floor r ord
  have ge := le_max_left (frame r).quotientGraph.girth A.girth
  by_cases special : p=11 <;> simp only [special,if_true,if_false] at budget floor <;> omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_adverse_tail_repairs
