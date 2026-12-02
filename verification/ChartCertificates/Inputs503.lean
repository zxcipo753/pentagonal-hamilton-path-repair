import ElevenPackedSource
import ChartCertificates.RupChart503Data

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect503
open CubicTrap.ElevenRup

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sourceCheck : checkInputs db 0 (chartCNF 5 0 3 (ElevenAtlas.atlas 5 0 3) (chartCuts 5 0 3)) = true := by
  rw [chartCNF_packed]
  decide +kernel

theorem sourceSize : (chartCNF 5 0 3 (ElevenAtlas.atlas 5 0 3) (chartCuts 5 0 3)).length = 969 := by
  rw [chartCNF_packed]
  decide +kernel

end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect503
