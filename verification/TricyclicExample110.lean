import ElevenAtlasReplay
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.TricyclicExample110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

private abbrev r : ZMod 11 := 5
def labels : List Nat := [
  0, 60, 64, 19, 15, 75, 79, 78, 77, 76, 51, 52, 53,
  54, 50, 55, 59, 14, 13, 12, 11, 10, 70, 74, 73, 72,
  71, 46, 47, 48, 68, 67, 66, 65, 69, 24, 23, 22, 21,
  20, 80, 84, 39, 35, 95, 99, 98, 97, 96, 16, 17, 18,
  93, 92, 91, 90, 94, 49, 45, 105, 106, 107, 108, 109, 9,
  5, 6, 7, 8, 83, 82, 81, 1, 2, 3, 4, 104, 100,
  101, 102, 103, 28, 27, 26, 25, 85, 86, 87, 88, 89, 44,
  40, 41, 42, 43, 63, 62, 61, 36, 37, 38, 58, 57, 56,
  31, 30, 34, 33, 32]
def path := labels.map vtx
def front := path.take 73
def tail := path.drop 76
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,4)

/-- A genuine adverse input with a nonempty strict tail at the three-cycle bound. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 11,v∈path ↔ v≠atlasHole r 4) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=33 ∧
    mate r (innerRim.f 0)=atlasHole r 4 ∧ mate r (innerRim.f 3)=outerRim.f 2 ∧
    ¬Uses path (innerRim.f 3) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel

theorem reaches_neighbour : ∃ n≤5,∃ Q z,Rotations (adj r) n path Q ∧
    IsEnd Q z ∧ adj r z (atlasHole r 4)=true :=
  verify_sound (P:=labels) (code:=724432926825) (by decide +kernel)

abbrev qgraph := (frame r).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def eight : Finset (Block 11) := ([5,6,7,8,11,12,17,20].map blockOf).toFinset

/-- The strict tail occupies exactly these eight physically labelled quotient blocks. -/
theorem occupied : tailOccupancy (frame r) tail=↑eight := by
  have calcList : (tail.map (frame r).block).toFinset=eight := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈eight
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The induced quotient has eight vertices and ten edges, hence rank three. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=8 ∧ Nat.card (qgraph.induce O).edgeSet=10 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑eight : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ eight}=8
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel

end CubicTrap.HaarPentagon.TricyclicExample110
#print axioms CubicTrap.HaarPentagon.TricyclicExample110.exact_counts
