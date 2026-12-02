import ChartCertificates.RupChart340Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect340
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b978 : checkBatch db hints 978 20 = true := by decide +kernel
private theorem b998 : checkBatch db hints 998 20 = true := by decide +kernel
private theorem b1018 : checkBatch db hints 1018 20 = true := by decide +kernel
private theorem b1038 : checkBatch db hints 1038 20 = true := by decide +kernel
private theorem b1058 : checkBatch db hints 1058 20 = true := by decide +kernel
private theorem b1078 : checkBatch db hints 1078 20 = true := by decide +kernel
private theorem b1098 : checkBatch db hints 1098 20 = true := by decide +kernel
private theorem b1118 : checkBatch db hints 1118 20 = true := by decide +kernel
private theorem b1138 : checkBatch db hints 1138 20 = true := by decide +kernel
private theorem b1158 : checkBatch db hints 1158 20 = true := by decide +kernel
private theorem b1178 : checkBatch db hints 1178 20 = true := by decide +kernel
private theorem b1198 : checkBatch db hints 1198 20 = true := by decide +kernel
private theorem b1218 : checkBatch db hints 1218 20 = true := by decide +kernel
private theorem b1238 : checkBatch db hints 1238 20 = true := by decide +kernel
private theorem b1258 : checkBatch db hints 1258 20 = true := by decide +kernel
private theorem b1278 : checkBatch db hints 1278 20 = true := by decide +kernel
private theorem b1298 : checkBatch db hints 1298 20 = true := by decide +kernel
private theorem b1318 : checkBatch db hints 1318 20 = true := by decide +kernel
private theorem b1338 : checkBatch db hints 1338 20 = true := by decide +kernel
private theorem b1358 : checkBatch db hints 1358 20 = true := by decide +kernel
private theorem b1378 : checkBatch db hints 1378 20 = true := by decide +kernel
private theorem b1398 : checkBatch db hints 1398 20 = true := by decide +kernel
private theorem b1418 : checkBatch db hints 1418 20 = true := by decide +kernel
private theorem b1438 : checkBatch db hints 1438 20 = true := by decide +kernel
private theorem b1458 : checkBatch db hints 1458 20 = true := by decide +kernel
private theorem b1478 : checkBatch db hints 1478 20 = true := by decide +kernel
private theorem b1498 : checkBatch db hints 1498 20 = true := by decide +kernel
private theorem b1518 : checkBatch db hints 1518 14 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a978 : ∀ k < 978, Holds v (db.get k)) : False := by
  have a998 := batchSound db hints 978 20 a978 b978
  have a1018 := batchSound db hints 998 20 a998 b998
  have a1038 := batchSound db hints 1018 20 a1018 b1018
  have a1058 := batchSound db hints 1038 20 a1038 b1038
  have a1078 := batchSound db hints 1058 20 a1058 b1058
  have a1098 := batchSound db hints 1078 20 a1078 b1078
  have a1118 := batchSound db hints 1098 20 a1098 b1098
  have a1138 := batchSound db hints 1118 20 a1118 b1118
  have a1158 := batchSound db hints 1138 20 a1138 b1138
  have a1178 := batchSound db hints 1158 20 a1158 b1158
  have a1198 := batchSound db hints 1178 20 a1178 b1178
  have a1218 := batchSound db hints 1198 20 a1198 b1198
  have a1238 := batchSound db hints 1218 20 a1218 b1218
  have a1258 := batchSound db hints 1238 20 a1238 b1238
  have a1278 := batchSound db hints 1258 20 a1258 b1258
  have a1298 := batchSound db hints 1278 20 a1278 b1278
  have a1318 := batchSound db hints 1298 20 a1298 b1298
  have a1338 := batchSound db hints 1318 20 a1318 b1318
  have a1358 := batchSound db hints 1338 20 a1338 b1338
  have a1378 := batchSound db hints 1358 20 a1358 b1358
  have a1398 := batchSound db hints 1378 20 a1378 b1378
  have a1418 := batchSound db hints 1398 20 a1398 b1398
  have a1438 := batchSound db hints 1418 20 a1418 b1418
  have a1458 := batchSound db hints 1438 20 a1438 b1438
  have a1478 := batchSound db hints 1458 20 a1458 b1458
  have a1498 := batchSound db hints 1478 20 a1478 b1478
  have a1518 := batchSound db hints 1498 20 a1498 b1498
  have a1532 := batchSound db hints 1518 14 a1518 b1518
  exact (absurdEmpty (v:=v) (a1532 1531 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect340
