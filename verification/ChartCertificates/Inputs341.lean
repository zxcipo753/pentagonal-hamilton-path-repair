import ElevenPackedSource
import ChartCertificates.RupChart341Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect341
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 4 1 (ElevenAtlas.atlas 3 4 1) (chartCuts 3 4 1)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 4 1 (ElevenAtlas.atlas 3 4 1) (chartCuts 3 4 1)).length = 1003 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect341
