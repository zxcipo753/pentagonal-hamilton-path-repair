import ChartCertificates.RupChart341Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect341
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b1003 : checkBatch db hints 1003 20 = true := by decide +kernel
private theorem b1023 : checkBatch db hints 1023 20 = true := by decide +kernel
private theorem b1043 : checkBatch db hints 1043 20 = true := by decide +kernel
private theorem b1063 : checkBatch db hints 1063 20 = true := by decide +kernel
private theorem b1083 : checkBatch db hints 1083 20 = true := by decide +kernel
private theorem b1103 : checkBatch db hints 1103 20 = true := by decide +kernel
private theorem b1123 : checkBatch db hints 1123 20 = true := by decide +kernel
private theorem b1143 : checkBatch db hints 1143 20 = true := by decide +kernel
private theorem b1163 : checkBatch db hints 1163 20 = true := by decide +kernel
private theorem b1183 : checkBatch db hints 1183 20 = true := by decide +kernel
private theorem b1203 : checkBatch db hints 1203 20 = true := by decide +kernel
private theorem b1223 : checkBatch db hints 1223 20 = true := by decide +kernel
private theorem b1243 : checkBatch db hints 1243 20 = true := by decide +kernel
private theorem b1263 : checkBatch db hints 1263 20 = true := by decide +kernel
private theorem b1283 : checkBatch db hints 1283 20 = true := by decide +kernel
private theorem b1303 : checkBatch db hints 1303 20 = true := by decide +kernel
private theorem b1323 : checkBatch db hints 1323 20 = true := by decide +kernel
private theorem b1343 : checkBatch db hints 1343 20 = true := by decide +kernel
private theorem b1363 : checkBatch db hints 1363 20 = true := by decide +kernel
private theorem b1383 : checkBatch db hints 1383 20 = true := by decide +kernel
private theorem b1403 : checkBatch db hints 1403 20 = true := by decide +kernel
private theorem b1423 : checkBatch db hints 1423 20 = true := by decide +kernel
private theorem b1443 : checkBatch db hints 1443 20 = true := by decide +kernel
private theorem b1463 : checkBatch db hints 1463 20 = true := by decide +kernel
private theorem b1483 : checkBatch db hints 1483 20 = true := by decide +kernel
private theorem b1503 : checkBatch db hints 1503 20 = true := by decide +kernel
private theorem b1523 : checkBatch db hints 1523 19 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a1003 : ∀ k < 1003, Holds v (db.get k)) : False := by
  have a1023 := batchSound db hints 1003 20 a1003 b1003
  have a1043 := batchSound db hints 1023 20 a1023 b1023
  have a1063 := batchSound db hints 1043 20 a1043 b1043
  have a1083 := batchSound db hints 1063 20 a1063 b1063
  have a1103 := batchSound db hints 1083 20 a1083 b1083
  have a1123 := batchSound db hints 1103 20 a1103 b1103
  have a1143 := batchSound db hints 1123 20 a1123 b1123
  have a1163 := batchSound db hints 1143 20 a1143 b1143
  have a1183 := batchSound db hints 1163 20 a1163 b1163
  have a1203 := batchSound db hints 1183 20 a1183 b1183
  have a1223 := batchSound db hints 1203 20 a1203 b1203
  have a1243 := batchSound db hints 1223 20 a1223 b1223
  have a1263 := batchSound db hints 1243 20 a1243 b1243
  have a1283 := batchSound db hints 1263 20 a1263 b1263
  have a1303 := batchSound db hints 1283 20 a1283 b1283
  have a1323 := batchSound db hints 1303 20 a1303 b1303
  have a1343 := batchSound db hints 1323 20 a1323 b1323
  have a1363 := batchSound db hints 1343 20 a1343 b1343
  have a1383 := batchSound db hints 1363 20 a1363 b1363
  have a1403 := batchSound db hints 1383 20 a1383 b1383
  have a1423 := batchSound db hints 1403 20 a1403 b1403
  have a1443 := batchSound db hints 1423 20 a1423 b1423
  have a1463 := batchSound db hints 1443 20 a1443 b1443
  have a1483 := batchSound db hints 1463 20 a1463 b1463
  have a1503 := batchSound db hints 1483 20 a1483 b1483
  have a1523 := batchSound db hints 1503 20 a1503 b1503
  have a1542 := batchSound db hints 1523 19 a1523 b1523
  exact (absurdEmpty (v:=v) (a1542 1541 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect341
