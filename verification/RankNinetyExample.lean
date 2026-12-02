import MinimumPortClosure
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.RankNinetyExample
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange SharpRepair Alternating PentEscape
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
private abbrev r : ZMod 31 := 2
private def vtx (k : ℕ) : Vertex 31 :=
  ((decide (155≤k), ((k/5 : ℕ) : ZMod 31)), (k : Fin 5))

def labels : List ℕ := [
  0, 1, 2, 3, 4, 239, 238, 237, 236, 235, 75, 79, 78, 273, 272, 271, 270, 274,
  39, 35, 36, 201, 202, 203, 8, 9, 5, 165, 166, 167, 168, 169, 89, 85, 86, 87,
  88, 283, 284, 49, 48, 47, 222, 221, 56, 57, 58, 253, 254, 19, 18, 213, 214, 210,
  50, 51, 52, 227, 228, 229, 149, 145, 146, 147, 148, 188, 187, 12, 11, 10, 170, 174,
  173, 172, 171, 6, 7, 182, 183, 143, 144, 140, 300, 301, 302, 127, 128, 129, 209, 205,
  45, 46, 211, 212, 37, 38, 233, 232, 231, 230, 234, 154, 150, 151, 152, 153, 193, 194,
  114, 110, 111, 276, 275, 279, 44, 43, 42, 217, 216, 215, 55, 59, 294, 290, 291, 126,
  125, 285, 286, 287, 112, 113, 308, 307, 132, 133, 134, 130, 131, 296, 295, 135, 136, 137,
  157, 156, 155, 159, 158, 118, 119, 115, 116, 117, 292, 293, 98, 97, 96, 261, 262, 263,
  68, 69, 304, 303, 108, 109, 189, 185, 186, 21, 20, 24, 259, 255, 95, 99, 179, 175,
  176, 177, 178, 138, 139, 219, 218, 23, 22, 197, 198, 199, 195, 196, 31, 32, 33, 34,
  30, 190, 191, 192, 17, 16, 181, 180, 184, 104, 103, 102, 277, 278, 83, 82, 81, 80,
  84, 164, 160, 161, 162, 163, 123, 124, 204, 200, 40, 41, 206, 207, 208, 13, 14, 249,
  245, 246, 247, 248, 53, 54, 289, 288, 93, 94, 90, 250, 251, 252, 77, 76, 241, 240,
  244, 243, 242, 67, 66, 65, 225, 226, 61, 62, 63, 258, 257, 256, 91, 92, 267, 266,
  101, 100, 260, 264, 29, 25, 26, 27, 28, 223, 224, 220, 60, 64, 299, 298, 297, 122,
  121, 120, 280, 281, 282, 107, 106, 105, 265, 269, 268, 73, 72, 71, 70, 74, 309, 305,
  306, 141, 142]
def path := labels.map vtx
def tail := path.drop 5
def front := path.take 2
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)
def destination := frameRim (frame r) (vtx 164)
def hole := vtx 15

theorem multiplier_order : orderOf (2 : ZMod 31)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- An adverse order spanning every vertex except label 15. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 31,v∈path ↔ v≠hole) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=304 ∧
    mate r (innerRim.f 0)=hole ∧ mate r (innerRim.f 2)=outerRim.f 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals decide +kernel

theorem full_palette : ∀c : Fin 5, ∃x : Vertex 31, x.2=c ∧ Uses path x (mate r x) := by
  unfold Uses
  decide +kernel

private abbrev qgraph := (frame r).quotientGraph
private def occupiedBlocks : Finset (Block 31) := ((List.range 61).map (fun j => (vtx (5*(j+1))).1)).toFinset
private theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 31) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The strict tail occupies 61 blocks and 150 quotient edges. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=61 ∧ Nat.card (qgraph.induce O).edgeSet=150 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 31))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=61
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel

/-- The two tips have unused partners at ports 1 and 3 of the same rim. -/
theorem repairs_by_rotations : RotationExposure (adj r) path hole := by
  obtain ⟨nd,law,span,_⟩ := adverse_path
  apply common_destination_exposes r destination hole nd law span
  all_goals first | decide +kernel | unfold Uses; decide +kernel

end CubicTrap.HaarPentagon.RankNinetyExample
#print axioms CubicTrap.HaarPentagon.RankNinetyExample.exact_counts
#print axioms CubicTrap.HaarPentagon.RankNinetyExample.repairs_by_rotations
