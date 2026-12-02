import ElevenPackedSource
import ChartCertificates.RupChart343Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect343
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 4 3 (ElevenAtlas.atlas 3 4 3) (chartCuts 3 4 3)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 4 3 (ElevenAtlas.atlas 3 4 3) (chartCuts 3 4 3)).length = 1036 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect343
