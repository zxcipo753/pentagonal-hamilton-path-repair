import DenseSixLayers
import DenseChartGeometry
import PrimeTricyclicRepair
import PentEscapeFrame

namespace CubicTrap.HaarPentagon.DenseSix
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 ElevenAtlas
open private depth state successors safe no_contact from DenseSixLayers
private abbrev V := Vertex 11
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem locate {n : Nat} {S Q : List V} (run : Rotations (adj (4 : ZMod 11)) n S Q)
    (origin : S=seed) (shorter : n<6) : ∃i<119,depth i≤n ∧ state i=Q := by
  induction run with
  | start => exact ⟨0,by decide,by decide,origin.symm⟩
  | @right n _ _ _ pre mv ih =>
      obtain ⟨i,_,di,eq⟩ := ih origin (by omega)
      have sm : i<58 := by by_contra! h; simp [depth,show ¬i<1 by omega,show ¬i<5 by omega,show ¬i<13 by omega,show ¬i<28 by omega,not_lt.mpr h] at di; omega
      obtain ⟨j,jb,dj,eqj⟩ := successors sm (List.mem_append_left _ (eq.symm ▸ mv))
      exact ⟨j,jb,by omega,eqj⟩
  | @left n _ _ _ pre mv ih =>
      obtain ⟨i,_,di,eq⟩ := ih origin (by omega)
      have sm : i<58 := by by_contra! h; simp [depth,show ¬i<1 by omega,show ¬i<5 by omega,show ¬i<13 by omega,show ¬i<28 by omega,not_lt.mpr h] at di; omega
      obtain ⟨j,jb,dj,eqj⟩ := successors sm (List.mem_append_right _ (List.mem_map.mpr ⟨_,eq.symm ▸ mv,rfl⟩))
      exact ⟨j,jb,by omega,eqj⟩

theorem lower_bound {n : Nat} {Q : List V} (run : Rotations (adj (4 : ZMod 11)) n seed Q)
    {z : V} (tip : IsEnd Q z) (hit : adj (4 : ZMod 11) z (atlasHole 4 0)=true) : 6≤n := by
  by_contra! shorter
  obtain ⟨i,ib,_,rfl⟩ := locate run rfl shorter
  have hn := no_contact i ib
  have c : sees (4 : ZMod 11) 0 (labels i)=true := by
    rcases tip with hd|tl
    · change ((labels i).map vtx).head? = some z at hd
      cases h : (labels i).head? with
      | none => simp [h] at hd
      | some x => simp [h] at hd; simp [sees,h,hd,hit]
    · change ((labels i).map vtx).getLast? = some z at tl
      cases h : (labels i).getLast? with
      | none => simp [h] at tl
      | some x => simp [h] at tl; simp [sees,h,tl,hit]
  simp [safe,c] at hn

theorem achieved : ∃ m≤6,∃Q z,Rotations (adj (4 : ZMod 11)) m seed Q ∧
    IsEnd Q z ∧ adj 4 z (atlasHole 4 0)=true :=
  verify_sound (r:=(4 : ZMod 11)) (k:=0) (n:=6) (code:=162273152476747) (P:=labels 0) (by decide +kernel)


open PentagonFactor.ShieldPort
private abbrev r : ZMod 11 := 4
def front := seed.take 66
def tail := seed.drop 69
private def outerRim := frameRim (frame r) (vtx 0)
private def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)

/-- An adverse five-colour order with the unoccupied vertex labelled 20. -/
theorem adverse_seed :
    seed.Nodup ∧ EdgeChain (adj r) seed ∧ (∀v : Vertex 11,v∈seed ↔ v≠atlasHole r 0) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    seed=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=40 ∧
    mate r (innerRim.f 0)=atlasHole r 0 ∧ mate r (innerRim.f 2)=outerRim.f 2 ∧
    ¬Uses seed (innerRim.f 2) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change seed.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel


theorem multiplier_order : orderOf (4 : ZMod 11)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem full_palette : ∀c : Fin 5,∃x : Vertex 11,x.2=c ∧ Uses seed x (mate r x) := by
  unfold Uses
  decide +kernel

abbrev qgraph := (frame r).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def occupiedBlocks : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18].map blockOf).toFinset

/-- The strict tail occupies exactly the listed quotient blocks. -/
theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The connected strict-tail quotient has 14 vertices and 24 edges, hence cycle rank 11. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=14 ∧ Nat.card (qgraph.induce O).edgeSet=24 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=14
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel



/-- The six-turn witness satisfies the same quantitative five-colour hypotheses as the upper bound. -/
theorem dense : DenseEleven.Dense seed := by
  unfold DenseEleven.Dense
  decide +kernel

end CubicTrap.HaarPentagon.DenseSix
#print axioms CubicTrap.HaarPentagon.DenseSix.lower_bound
#print axioms CubicTrap.HaarPentagon.DenseSix.achieved
#print axioms CubicTrap.HaarPentagon.DenseSix.dense
