import ElevenPackedSource
import ChartCertificates.RupChart943Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect943
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 4 3 (ElevenAtlas.atlas 9 4 3) (chartCuts 9 4 3)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 4 3 (ElevenAtlas.atlas 9 4 3) (chartCuts 9 4 3)).length = 1028 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect943
