import ElevenPackedSource
import ChartCertificates.RupChart901Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect901
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 9 0 1 (ElevenAtlas.atlas 9 0 1) (chartCuts 9 0 1)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 9 0 1 (ElevenAtlas.atlas 9 0 1) (chartCuts 9 0 1)).length = 969 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect901
