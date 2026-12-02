import ElevenPackedSource
import ChartCertificates.RupChart543Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect543
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 5 4 3 (ElevenAtlas.atlas 5 4 3) (chartCuts 5 4 3)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 5 4 3 (ElevenAtlas.atlas 5 4 3) (chartCuts 5 4 3)).length = 1027 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect543
