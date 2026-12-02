import ElevenPackedSource
import ChartCertificates.RupChart940Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect940
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 4 0 (ElevenAtlas.atlas 9 4 0) (chartCuts 9 4 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 4 0 (ElevenAtlas.atlas 9 4 0) (chartCuts 9 4 0)).length = 975 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect940
