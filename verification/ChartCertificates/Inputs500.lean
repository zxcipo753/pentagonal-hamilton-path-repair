import ElevenPackedSource
import ChartCertificates.RupChart500Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect500
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 5 0 0 (ElevenAtlas.atlas 5 0 0) (chartCuts 5 0 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 5 0 0 (ElevenAtlas.atlas 5 0 0) (chartCuts 5 0 0)).length = 1101 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect500
