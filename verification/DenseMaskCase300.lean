import DenseChartCheck

namespace CubicTrap.HaarPentagon.DenseEleven

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart300 : reducedChart 3 0 0=true := by decide +kernel

end CubicTrap.HaarPentagon.DenseEleven
