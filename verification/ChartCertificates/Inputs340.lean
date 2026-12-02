import ElevenPackedSource
import ChartCertificates.RupChart340Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect340
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 3 4 0 (ElevenAtlas.atlas 3 4 0) (chartCuts 3 4 0)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 3 4 0 (ElevenAtlas.atlas 3 4 0) (chartCuts 3 4 0)).length = 978 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect340
