import ElevenPackedSource
import ChartCertificates.RupChart302Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect302
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 0 2 (ElevenAtlas.atlas 3 0 2) (chartCuts 3 0 2)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 0 2 (ElevenAtlas.atlas 3 0 2) (chartCuts 3 0 2)).length = 969 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect302
