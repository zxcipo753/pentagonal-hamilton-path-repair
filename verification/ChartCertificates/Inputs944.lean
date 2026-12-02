import ElevenPackedSource
import ChartCertificates.RupChart944Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect944
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 4 4 (ElevenAtlas.atlas 9 4 4) (chartCuts 9 4 4)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 4 4 (ElevenAtlas.atlas 9 4 4) (chartCuts 9 4 4)).length = 969 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect944
