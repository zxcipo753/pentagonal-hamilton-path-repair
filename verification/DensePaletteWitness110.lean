import PaletteDistance
import ElevenAtlasReplay
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.DensePaletteWitness110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

private abbrev r : ZMod 11 := 3
def labels : List Nat := [
  0, 60, 64, 44, 43, 68, 67, 66, 51, 52, 97, 98, 99,
  24, 20, 80, 81, 11, 10, 70, 74, 73, 48, 47, 92, 93,
  94, 19, 18, 17, 62, 61, 46, 45, 49, 69, 65, 5, 6,
  7, 107, 108, 28, 27, 72, 71, 1, 2, 3, 4, 79, 78,
  53, 54, 50, 55, 59, 58, 33, 34, 109, 105, 106, 36, 37,
  82, 83, 84, 9, 8, 88, 87, 42, 41, 56, 57, 12, 13,
  14, 89, 85, 86, 16, 15, 75, 76, 77, 32, 31, 30, 90,
  91, 21, 22, 23, 103, 102, 101, 100, 104, 29, 25, 26, 96,
  95, 35, 39, 38, 63]
def path := labels.map vtx
def front := path.take 47
def tail := path.drop 50
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)

/-- An adverse five-colour order with the unoccupied vertex labelled 40. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 11,v∈path ↔ v≠atlasHole r 0) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=59 ∧
    mate r (innerRim.f 0)=atlasHole r 0 ∧ mate r (innerRim.f 2)=outerRim.f 2 ∧
    ¬Uses path (innerRim.f 2) (outerRim.f 2) := by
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
/-- One right rotation about vertex 64 exposes vertex 44 beside the hole. -/

theorem reaches_neighbour : ∃Q,Rotations (adj r) 1 path Q ∧ IsEnd Q (vtx 44) ∧
    adj r (vtx 44) (atlasHole r 0)=true := by
  let L := labels.take 3 ++ (labels.drop 3).reverse
  refine ⟨L.map vtx,.right .start (CubicTrap.HaarPentagon.ElevenAtlas.pivotList_sound (j:=2) (by decide +kernel)),
    .inr (by decide +kernel),by decide +kernel⟩

theorem no_immediate_extension : ∀z,IsEnd path z → adj r z (atlasHole r 0)=false := by
  intro z tip
  rcases tip with hd|tl
  · change path.head? = some z at hd
    have ref : path.head?=some (vtx 0) := by decide +kernel
    cases Option.some.inj (ref.symm.trans hd)
    decide +kernel
  · have ref : path.getLast?=some (vtx 63) := by decide +kernel
    cases Option.some.inj (ref.symm.trans tl)
    decide +kernel

abbrev qgraph := (frame r).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def occupiedBlocks : Finset (Block 11) := ([1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21].map blockOf).toFinset

/-- The strict tail occupies exactly the listed quotient blocks. -/
theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The connected strict-tail quotient has 18 vertices and 38 edges, hence cycle rank 21. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=18 ∧ Nat.card (qgraph.induce O).edgeSet=38 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=18
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel


/-- The five numbers include the contribution of both path ends. -/
theorem colour_profile : ∀c : Fin 5,
    2 * PaletteDistance.internalCount (fun x : Vertex 11=>decide (x.2=c)) path +
    PaletteDistance.tips (fun x : Vertex 11=>decide (x.2=c)) path =
    (![17,18,18,17,18] : Fin 5 → Nat) c := by decide +kernel

/-- No path omitting any matching colour is obtainable from this seed at total
rotation and exchange budget below fifteen, even without prescribing the final strip. -/
theorem descent_cost {a b k : Nat} {u v q : List (Vertex 11)} (c : Fin 5)
    (pre : Rotations (adj r) a path u) (perm : u.Perm v)
    (swap : AtMost k u v) (post : Rotations (adj r) b v q) (legal : EdgeChain (adj r) q)
    (empty : ∀x : Vertex 11,x.2=c → ¬Uses q x (mate r x)) : 15 ≤ a+k+b := by
  have h := PaletteDistance.omission_protocol (fun x : Vertex 11=>decide (x.2=c)) pre perm swap post
    ((PaletteDistance.colour_omitted_iff r c q legal).2 empty)
  rw [colour_profile] at h
  have low (i : Fin 5) : 17 ≤ (![17,18,18,17,18] : Fin 5 → Nat) i := by decide +revert
  have := low c
  omega

end CubicTrap.HaarPentagon.DensePaletteWitness110
#print axioms CubicTrap.HaarPentagon.DensePaletteWitness110.exact_counts
#print axioms CubicTrap.HaarPentagon.DensePaletteWitness110.descent_cost
