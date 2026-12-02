import ElevenPackedSource
import ChartCertificates.RupChart300Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect300
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 0 0 (ElevenAtlas.atlas 3 0 0) (chartCuts 3 0 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 0 0 (ElevenAtlas.atlas 3 0 0) (chartCuts 3 0 0)).length = 1131 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect300
