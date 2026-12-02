import PaletteChartOverlap

namespace CubicTrap.HaarPentagon.PaletteChartOverlap
open ElevenAtlas
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

def gapOK (mask : Nat) (entry : Nat × Nat) : Bool :=
  decide (26 ≤ missingCount mask (unpack 109 entry.1))

theorem checked0 : ∀ c : Fin 5,(atlas 3 4 c.val).all (gapOK mask0) = true := by
  decide +kernel

theorem checked4 : ∀ c : Fin 5,(atlas 4 0 c.val).all (gapOK mask4) = true := by
  decide +kernel

theorem checked33 : ∀ c : Fin 5,(atlas 4 4 c.val).all (gapOK mask33) = true := by
  decide +kernel

theorem checked34 : ∀ c : Fin 5,(atlas 3 0 c.val).all (gapOK mask34) = true := by
  decide +kernel

end CubicTrap.HaarPentagon.PaletteChartOverlap
