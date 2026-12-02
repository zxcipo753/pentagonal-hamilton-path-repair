import ElevenPackedSource
import ChartCertificates.RupChart342Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect342
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 4 2 (ElevenAtlas.atlas 3 4 2) (chartCuts 3 4 2)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 4 2 (ElevenAtlas.atlas 3 4 2) (chartCuts 3 4 2)).length = 1483 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect342
