import ChartCertificates.RupChart440Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect440
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b974 : checkBatch db hints 974 20 = true := by decide +kernel
private theorem b994 : checkBatch db hints 994 20 = true := by decide +kernel
private theorem b1014 : checkBatch db hints 1014 20 = true := by decide +kernel
private theorem b1034 : checkBatch db hints 1034 20 = true := by decide +kernel
private theorem b1054 : checkBatch db hints 1054 20 = true := by decide +kernel
private theorem b1074 : checkBatch db hints 1074 20 = true := by decide +kernel
private theorem b1094 : checkBatch db hints 1094 20 = true := by decide +kernel
private theorem b1114 : checkBatch db hints 1114 20 = true := by decide +kernel
private theorem b1134 : checkBatch db hints 1134 20 = true := by decide +kernel
private theorem b1154 : checkBatch db hints 1154 20 = true := by decide +kernel
private theorem b1174 : checkBatch db hints 1174 20 = true := by decide +kernel
private theorem b1194 : checkBatch db hints 1194 20 = true := by decide +kernel
private theorem b1214 : checkBatch db hints 1214 20 = true := by decide +kernel
private theorem b1234 : checkBatch db hints 1234 20 = true := by decide +kernel
private theorem b1254 : checkBatch db hints 1254 20 = true := by decide +kernel
private theorem b1274 : checkBatch db hints 1274 20 = true := by decide +kernel
private theorem b1294 : checkBatch db hints 1294 20 = true := by decide +kernel
private theorem b1314 : checkBatch db hints 1314 20 = true := by decide +kernel
private theorem b1334 : checkBatch db hints 1334 20 = true := by decide +kernel
private theorem b1354 : checkBatch db hints 1354 20 = true := by decide +kernel
private theorem b1374 : checkBatch db hints 1374 20 = true := by decide +kernel
private theorem b1394 : checkBatch db hints 1394 8 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a974 : ∀ k < 974, Holds v (db.get k)) : False := by
  have a994 := batchSound db hints 974 20 a974 b974
  have a1014 := batchSound db hints 994 20 a994 b994
  have a1034 := batchSound db hints 1014 20 a1014 b1014
  have a1054 := batchSound db hints 1034 20 a1034 b1034
  have a1074 := batchSound db hints 1054 20 a1054 b1054
  have a1094 := batchSound db hints 1074 20 a1074 b1074
  have a1114 := batchSound db hints 1094 20 a1094 b1094
  have a1134 := batchSound db hints 1114 20 a1114 b1114
  have a1154 := batchSound db hints 1134 20 a1134 b1134
  have a1174 := batchSound db hints 1154 20 a1154 b1154
  have a1194 := batchSound db hints 1174 20 a1174 b1174
  have a1214 := batchSound db hints 1194 20 a1194 b1194
  have a1234 := batchSound db hints 1214 20 a1214 b1214
  have a1254 := batchSound db hints 1234 20 a1234 b1234
  have a1274 := batchSound db hints 1254 20 a1254 b1254
  have a1294 := batchSound db hints 1274 20 a1274 b1274
  have a1314 := batchSound db hints 1294 20 a1294 b1294
  have a1334 := batchSound db hints 1314 20 a1314 b1314
  have a1354 := batchSound db hints 1334 20 a1334 b1334
  have a1374 := batchSound db hints 1354 20 a1354 b1354
  have a1394 := batchSound db hints 1374 20 a1374 b1374
  have a1402 := batchSound db hints 1394 8 a1394 b1394
  exact (absurdEmpty (v:=v) (a1402 1401 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect440
