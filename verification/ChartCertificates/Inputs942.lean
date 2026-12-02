import ElevenPackedSource
import ChartCertificates.RupChart942Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect942
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 4 2 (ElevenAtlas.atlas 9 4 2) (chartCuts 9 4 2)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 4 2 (ElevenAtlas.atlas 9 4 2) (chartCuts 9 4 2)).length = 1530 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect942
