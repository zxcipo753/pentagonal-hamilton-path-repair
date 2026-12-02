import ChartCertificates.RupChart304Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect304
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b969 : checkBatch db hints 969 2 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a969 : ∀ k < 969, Holds v (db.get k)) : False := by
  have a971 := batchSound db hints 969 2 a969 b969
  exact (absurdEmpty (v:=v) (a971 970 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect304
