import ChartCertificates.RupChart540Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect540
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b988 : checkBatch db hints 988 20 = true := by decide +kernel
private theorem b1008 : checkBatch db hints 1008 20 = true := by decide +kernel
private theorem b1028 : checkBatch db hints 1028 20 = true := by decide +kernel
private theorem b1048 : checkBatch db hints 1048 20 = true := by decide +kernel
private theorem b1068 : checkBatch db hints 1068 20 = true := by decide +kernel
private theorem b1088 : checkBatch db hints 1088 20 = true := by decide +kernel
private theorem b1108 : checkBatch db hints 1108 20 = true := by decide +kernel
private theorem b1128 : checkBatch db hints 1128 20 = true := by decide +kernel
private theorem b1148 : checkBatch db hints 1148 20 = true := by decide +kernel
private theorem b1168 : checkBatch db hints 1168 20 = true := by decide +kernel
private theorem b1188 : checkBatch db hints 1188 20 = true := by decide +kernel
private theorem b1208 : checkBatch db hints 1208 20 = true := by decide +kernel
private theorem b1228 : checkBatch db hints 1228 20 = true := by decide +kernel
private theorem b1248 : checkBatch db hints 1248 20 = true := by decide +kernel
private theorem b1268 : checkBatch db hints 1268 20 = true := by decide +kernel
private theorem b1288 : checkBatch db hints 1288 20 = true := by decide +kernel
private theorem b1308 : checkBatch db hints 1308 20 = true := by decide +kernel
private theorem b1328 : checkBatch db hints 1328 20 = true := by decide +kernel
private theorem b1348 : checkBatch db hints 1348 20 = true := by decide +kernel
private theorem b1368 : checkBatch db hints 1368 16 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a988 : ∀ k < 988, Holds v (db.get k)) : False := by
  have a1008 := batchSound db hints 988 20 a988 b988
  have a1028 := batchSound db hints 1008 20 a1008 b1008
  have a1048 := batchSound db hints 1028 20 a1028 b1028
  have a1068 := batchSound db hints 1048 20 a1048 b1048
  have a1088 := batchSound db hints 1068 20 a1068 b1068
  have a1108 := batchSound db hints 1088 20 a1088 b1088
  have a1128 := batchSound db hints 1108 20 a1108 b1108
  have a1148 := batchSound db hints 1128 20 a1128 b1128
  have a1168 := batchSound db hints 1148 20 a1148 b1148
  have a1188 := batchSound db hints 1168 20 a1168 b1168
  have a1208 := batchSound db hints 1188 20 a1188 b1188
  have a1228 := batchSound db hints 1208 20 a1208 b1208
  have a1248 := batchSound db hints 1228 20 a1228 b1228
  have a1268 := batchSound db hints 1248 20 a1248 b1248
  have a1288 := batchSound db hints 1268 20 a1268 b1268
  have a1308 := batchSound db hints 1288 20 a1288 b1288
  have a1328 := batchSound db hints 1308 20 a1308 b1308
  have a1348 := batchSound db hints 1328 20 a1328 b1328
  have a1368 := batchSound db hints 1348 20 a1348 b1348
  have a1384 := batchSound db hints 1368 16 a1368 b1368
  exact (absurdEmpty (v:=v) (a1384 1383 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect540
