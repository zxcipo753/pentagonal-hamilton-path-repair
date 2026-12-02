import ElevenPackedSource
import ChartCertificates.RupChart441Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect441
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 4 4 1 (ElevenAtlas.atlas 4 4 1) (chartCuts 4 4 1)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 4 4 1 (ElevenAtlas.atlas 4 4 1) (chartCuts 4 4 1)).length = 1017 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect441
