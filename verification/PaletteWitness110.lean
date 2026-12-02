import PaletteDistance
import ElevenAtlasReplay
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.PaletteWitness110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

private abbrev r : ZMod 11 := 3
def labels : List Nat := [
  0, 1, 2, 3, 4, 79, 78, 53, 52, 97, 98, 18, 19,
  94, 90, 30, 31, 101, 102, 103, 104, 100, 40, 41, 56, 55,
  59, 58, 57, 12, 11, 81, 80, 20, 21, 91, 92, 93, 13,
  14, 10, 70, 71, 72, 27, 28, 108, 109, 34, 33, 32, 77,
  76, 75, 15, 16, 17, 62, 63, 38, 39, 35, 36, 37, 82,
  83, 84, 9, 8, 88, 89, 85, 25, 26, 96, 95, 99, 24,
  23, 22, 67, 68, 69, 49, 45, 105, 106, 107, 7, 6, 5,
  65, 66, 51, 50, 54, 74, 73, 48, 47, 46, 61, 60, 64,
  44, 43, 42, 87, 86]
def path := labels.map vtx
def front := path.take 2
def tail := path.drop 5
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,4)

/-- An adverse five-colour order with the unoccupied vertex labelled 29. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 11,v∈path ↔ v≠atlasHole r 4) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=104 ∧
    mate r (innerRim.f 0)=atlasHole r 4 ∧ mate r (innerRim.f 3)=outerRim.f 2 ∧
    ¬Uses path (innerRim.f 3) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel


theorem multiplier_order : orderOf (3 : ZMod 11)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem full_palette : ∀c : Fin 5,∃x : Vertex 11,x.2=c ∧ Uses path x (mate r x) := by
  unfold Uses
  decide +kernel

open private CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound from ElevenAtlasReplay
/-- One right rotation about vertex 85 exposes vertex 25 beside the hole. -/

theorem reaches_neighbour : ∃Q,Rotations (adj r) 1 path Q ∧ IsEnd Q (vtx 25) ∧
    adj r (vtx 25) (atlasHole r 4)=true := by
  let L := labels.take 72 ++ (labels.drop 72).reverse
  refine ⟨L.map vtx,.right .start (CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=71) (by decide +kernel)),
    .inr (by decide +kernel),by decide +kernel⟩

theorem no_immediate_extension : ∀z,IsEnd path z → adj r z (atlasHole r 4)=false := by
  intro z tip
  rcases tip with hd|tl
  · change path.head? = some z at hd
    have ref : path.head?=some (vtx 0) := by decide +kernel
    cases Option.some.inj (ref.symm.trans hd)
    decide +kernel
  · have ref : path.getLast?=some (vtx 86) := by decide +kernel
    cases Option.some.inj (ref.symm.trans tl)
    decide +kernel

abbrev qgraph := (frame r).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def occupiedBlocks : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21].map blockOf).toFinset

/-- The strict tail occupies exactly all quotient blocks except the left zero block. -/
theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The connected strict-tail quotient has 21 vertices and 50 edges, hence cycle rank 30. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=21 ∧ Nat.card (qgraph.induce O).edgeSet=50 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=21
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel


/-- The five numbers include the contribution of both path ends. -/
theorem colour_profile : ∀c : Fin 5,
    2 * PaletteDistance.internalCount (fun x : Vertex 11=>decide (x.2=c)) path +
    PaletteDistance.tips (fun x : Vertex 11=>decide (x.2=c)) path =
    (![17,15,18,14,16] : Fin 5 → Nat) c := by decide +kernel

/-- No path omitting any matching colour is obtainable from this seed at total
rotation and exchange budget below twelve, even without prescribing the final strip. -/
theorem descent_cost {a b k : Nat} {u v q : List (Vertex 11)} (c : Fin 5)
    (pre : Rotations (adj r) a path u) (perm : u.Perm v)
    (swap : AtMost k u v) (post : Rotations (adj r) b v q) (legal : EdgeChain (adj r) q)
    (empty : ∀x : Vertex 11,x.2=c → ¬Uses q x (mate r x)) : 12 ≤ a+k+b := by
  have h := PaletteDistance.omission_protocol (fun x : Vertex 11=>decide (x.2=c)) pre perm swap post
    ((PaletteDistance.colour_omitted_iff r c q legal).2 empty)
  rw [colour_profile] at h
  have low (i : Fin 5) : 14 ≤ (![17,15,18,14,16] : Fin 5 → Nat) i := by decide +revert
  have := low c
  omega

end CubicTrap.HaarPentagon.PaletteWitness110
#print axioms CubicTrap.HaarPentagon.PaletteWitness110.exact_counts
#print axioms CubicTrap.HaarPentagon.PaletteWitness110.descent_cost
