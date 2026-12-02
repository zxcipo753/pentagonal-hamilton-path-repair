import ForkCardinality
import FixedSwitch110

namespace CubicTrap.HaarPentagon.FixedSwitch110
open PentagonFactor PortApproach Posa PosaExchange Alternating SharpRepair OriginalContact110 ElevenAtlas
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
private abbrev r : ZMod 11 := 3
private abbrev h := atlasHole r 0

private def leftSwitch : EndSwitch (frame r) where
  tip := vtx 0
  other := vtx 3
  pivot := vtx 4
  cap := [0,1,2,3].map vtx
  rest := path.drop 5
  first := by decide
  alternate := by decide
  enters := by decide +kernel
  chord := by decide
  oldRim := by decide
  newRim := by decide

private def rightSwitch : EndSwitch (frame r) where
  tip := vtx 80
  other := vtx 82
  pivot := vtx 81
  cap := [80,84,83,82].map vtx
  rest := path.reverse.drop 5
  first := by decide
  alternate := by decide
  enters := by decide +kernel
  chord := by decide
  oldRim := by decide
  newRim := by decide

private theorem status :
    PortFork r path (vtx 4) (vtx 0) (vtx 3) ∧
    PortFork r path (vtx 81) (vtx 80) (vtx 82) := by
  unfold PortFork
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> unfold Uses <;> decide +kernel

/-- This previously verified rank-30 input has all four quiet corners and
exactly eight oriented punctured Hamilton paths over its old matching. -/
theorem signature_cardinality :
    Nat.card {T : List (Vertex 11) // Neutral (frame r) path T}=4 ∧
    Nat.card {T : List (Vertex 11) // SignatureOrder r h path T}=8 := by
  apply fork_cardinality r h adverse_path.1 adverse_path.2.1 adverse_path.2.2.1 leftSwitch rightSwitch
  · decide +kernel
  · decide +kernel
  · exact ⟨(path.drop 5).take 99,by decide +kernel⟩
  · decide
  · decide
  · decide
  · exact status.1
  · exact status.2

end CubicTrap.HaarPentagon.FixedSwitch110
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.signature_cardinality
