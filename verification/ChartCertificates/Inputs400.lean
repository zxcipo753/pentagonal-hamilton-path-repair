import ElevenPackedSource
import ChartCertificates.RupChart400Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect400
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 4 0 0 (ElevenAtlas.atlas 4 0 0) (chartCuts 4 0 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 4 0 0 (ElevenAtlas.atlas 4 0 0) (chartCuts 4 0 0)).length = 1050 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect400
