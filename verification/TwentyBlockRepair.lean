import NonsparseClosedSpine
import ListCycleCoordinates
import ExteriorCycleSize
import SmallOccupancyRepair
import EvenOccupancyRepair

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Coordinates for the exterior cycle of a failed nonsparse order, with
the contracted hexagon embedded at six of its sites. -/
theorem failure_exterior_coordinates (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    ∃k : ℕ,k=Nat.card O ∧ ∃b : Fin 6 → Block p, Function.Injective b ∧
      (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
      ∃v : Fin (k+1) → Block p, Function.Injective v ∧ (∀t,g.quotientGraph.Adj (v t) (v (t+1))) ∧
        (∀t i j,v t=b i → v (t+1)=b j → False) ∧ (∀j,∃t,v t=b j) := by
  classical
  intro g P O T S nd law span rank dense bad
  obtain ⟨_,b,inj,_,inc,ring,_,_⟩ := nonsparse_failure_hexagon r ord away H D center far outer K R head last nz nd law span rank dense bad
  obtain ⟨sub,outside,_,q,ndq,covers,hq,tq,line,back⟩ := nonsparse_failure_closed_spine r ord away H D center far outer K R head last nz nd law span rank dense bad
  let d := g.block (D.f 0)
  let F := g.block (H.f i)
  let E (x y : Block p) := g.quotientGraph.Adj x y ∧ ¬(x∈S ∧ y∈S)
  let C := d::q
  have inq (y) : y∈q ↔ y∈O := by
    rw [←List.mem_toFinset,covers,Set.mem_toFinset]
  have nC : C.Nodup := List.nodup_cons.mpr ⟨fun hm=>outside ((inq _).mp hm),ndq⟩
  have sz : C.length=Nat.card O+1 := by
    change q.length+1=_
    rw [←List.toFinset_card_of_nodup ndq,covers]
    exact congrArg (·+1) (Set.ncard_eq_toFinset_card' O).symm
  have tailC : C.getLast?=some F := by
    cases q with
    | nil => simp at tq
    | cons x xs => exact tq
  letI : NeZero C.length := ⟨by rw [sz]; omega⟩
  obtain ⟨v,vi,steps,every⟩ := cyclic_list_coordinates (rel:=E) C nC (show C.head?=some d from rfl) tailC line back
  change q.length+1=Nat.card O+1 at sz
  refine ⟨q.length,by omega,b,inj,ring,v,vi,fun t=>(steps t).1,?_,?_⟩
  · intro t i j hi hj
    exact (steps t).2 ⟨hi ▸ inc i,hj ▸ inc j⟩
  · exact fun i=>every _ (List.mem_cons_of_mem _ ((inq _).mpr (sub (inc i))))

/-- Every nonsparse adverse order through rank six with at most twenty
strictly occupied blocks repairs under the complete exchange protocol. -/
theorem twenty_occupied_blocks_repair (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    Nat.card O≤20 → HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  classical
  intro g P O T S nd law span rank dense small
  by_contra bad
  have wide : 16<Nat.card O := by
    by_contra! low
    exact bad (nonsparse_small_occupancy_repairs r ord away H D center far outer K R head last nz nd law span rank dense low)
  have odd : Nat.card O%2≠0 := fun even=>bad (nonsparse_even_occupancy_repairs r ord away H D center far outer K R head last nz nd law span rank dense even)
  obtain ⟨k,hk,b,inj,ring,v,vi,step,off,hit⟩ := failure_exterior_coordinates r ord away H D center far outer K R head last nz nd law span rank dense bad
  change k=Nat.card O at hk
  have lb := exterior_cycle_size g.quotientGraph (by simpa [away,g] using contact_quotient_girth_floor r ord)
    b inj ring (show 7≤k+1 by omega) v vi step off hit
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.twenty_occupied_blocks_repair
