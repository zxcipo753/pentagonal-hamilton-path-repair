import ElevenPackedSource
import ChartCertificates.RupChart900Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect900
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 0 0 (ElevenAtlas.atlas 9 0 0) (chartCuts 9 0 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 0 0 (ElevenAtlas.atlas 9 0 0) (chartCuts 9 0 0)).length = 1147 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect900
