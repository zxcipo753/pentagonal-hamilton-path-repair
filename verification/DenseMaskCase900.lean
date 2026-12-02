import DenseChartCheck

namespace CubicTrap.HaarPentagon.DenseEleven

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart900 : reducedChart 9 0 0=true := by decide +kernel

end CubicTrap.HaarPentagon.DenseEleven
