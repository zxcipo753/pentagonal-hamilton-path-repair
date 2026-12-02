import ElevenPackedSource
import ChartCertificates.RupChart541Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect541
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 5 4 1 (ElevenAtlas.atlas 5 4 1) (chartCuts 5 4 1)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 5 4 1 (ElevenAtlas.atlas 5 4 1) (chartCuts 5 4 1)).length = 1009 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect541
