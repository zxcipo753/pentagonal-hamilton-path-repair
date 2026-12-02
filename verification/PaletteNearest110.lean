import PaletteWitness110
import HoleEndProjection

namespace CubicTrap.HaarPentagon.PaletteWitness110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
private abbrev s0 : ZMod 11 := 3
def nearLabels : List Nat := [
  0, 60, 61, 62, 63, 64, 44, 43, 42, 41, 40, 100, 104,
  103, 102, 101, 31, 30, 90, 94, 93, 92, 91, 21, 20, 80,
  81, 11, 12, 13, 14, 10, 70, 71, 1, 2, 3, 4, 79,
  78, 77, 32, 33, 34, 109, 108, 107, 7, 8, 9, 84, 83,
  82, 37, 38, 39, 59, 58, 57, 56, 55, 50, 51, 66, 65,
  5, 6, 76, 75, 15, 19, 18, 17, 16, 86, 87, 88, 89,
  85, 25, 26, 96, 95, 35, 36, 106, 105, 45, 46, 47, 48,
  49, 69, 68, 67, 22, 23, 24, 99, 98, 97, 52, 53, 54,
  74, 73, 72, 27, 28]
def nearPath := nearLabels.map vtx
/-- A nearest four-colour adverse target for ordinary undirected edge replacement. -/
theorem nearest_properties :
    let K := nearPath.take 35
    let R := nearPath.drop 38
    nearPath.Nodup ∧ EdgeChain (adj s0) nearPath ∧ (∀x : Vertex 11,x∈nearPath ↔ x≠atlasHole s0 4) ∧
    K.head?=some (outerRim.f 0) ∧ K.getLast?=some (outerRim.f 1) ∧ R≠[] ∧
    nearPath=K++outerRim.f 2::outerRim.f 3::outerRim.f 4::R ∧
    (∀x : Vertex 11,x.2=3 → ¬Uses nearPath x (mate s0 x)) ∧
    ¬Uses nearPath (innerRim.f 3) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change nearPath.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel

/-- This bound is for the number of simultaneously replaced edges, independent
of the intermediate-rotation dynamics. -/
theorem nearest_cost : AtMost 26 path nearPath := by
  apply (HoleSubdivision.budget_iff_insertions (by decide +kernel : path.length=nearPath.length)).mpr
  decide +kernel

end CubicTrap.HaarPentagon.PaletteWitness110
#print axioms CubicTrap.HaarPentagon.PaletteWitness110.nearest_cost
