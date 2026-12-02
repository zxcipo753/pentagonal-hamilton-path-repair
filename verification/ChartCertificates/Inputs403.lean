import ElevenPackedSource
import ChartCertificates.RupChart403Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect403
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 4 0 3 (ElevenAtlas.atlas 4 0 3) (chartCuts 4 0 3)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 4 0 3 (ElevenAtlas.atlas 4 0 3) (chartCuts 4 0 3)).length = 969 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect403
