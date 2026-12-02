import ChartCertificates.RupChart940Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect940
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b975 : checkBatch db hints 975 20 = true := by decide +kernel
private theorem b995 : checkBatch db hints 995 20 = true := by decide +kernel
private theorem b1015 : checkBatch db hints 1015 20 = true := by decide +kernel
private theorem b1035 : checkBatch db hints 1035 20 = true := by decide +kernel
private theorem b1055 : checkBatch db hints 1055 20 = true := by decide +kernel
private theorem b1075 : checkBatch db hints 1075 20 = true := by decide +kernel
private theorem b1095 : checkBatch db hints 1095 20 = true := by decide +kernel
private theorem b1115 : checkBatch db hints 1115 20 = true := by decide +kernel
private theorem b1135 : checkBatch db hints 1135 20 = true := by decide +kernel
private theorem b1155 : checkBatch db hints 1155 20 = true := by decide +kernel
private theorem b1175 : checkBatch db hints 1175 20 = true := by decide +kernel
private theorem b1195 : checkBatch db hints 1195 20 = true := by decide +kernel
private theorem b1215 : checkBatch db hints 1215 20 = true := by decide +kernel
private theorem b1235 : checkBatch db hints 1235 20 = true := by decide +kernel
private theorem b1255 : checkBatch db hints 1255 20 = true := by decide +kernel
private theorem b1275 : checkBatch db hints 1275 20 = true := by decide +kernel
private theorem b1295 : checkBatch db hints 1295 20 = true := by decide +kernel
private theorem b1315 : checkBatch db hints 1315 20 = true := by decide +kernel
private theorem b1335 : checkBatch db hints 1335 20 = true := by decide +kernel
private theorem b1355 : checkBatch db hints 1355 20 = true := by decide +kernel
private theorem b1375 : checkBatch db hints 1375 20 = true := by decide +kernel
private theorem b1395 : checkBatch db hints 1395 20 = true := by decide +kernel
private theorem b1415 : checkBatch db hints 1415 20 = true := by decide +kernel
private theorem b1435 : checkBatch db hints 1435 20 = true := by decide +kernel
private theorem b1455 : checkBatch db hints 1455 20 = true := by decide +kernel
private theorem b1475 : checkBatch db hints 1475 12 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a975 : ∀ k < 975, Holds v (db.get k)) : False := by
  have a995 := batchSound db hints 975 20 a975 b975
  have a1015 := batchSound db hints 995 20 a995 b995
  have a1035 := batchSound db hints 1015 20 a1015 b1015
  have a1055 := batchSound db hints 1035 20 a1035 b1035
  have a1075 := batchSound db hints 1055 20 a1055 b1055
  have a1095 := batchSound db hints 1075 20 a1075 b1075
  have a1115 := batchSound db hints 1095 20 a1095 b1095
  have a1135 := batchSound db hints 1115 20 a1115 b1115
  have a1155 := batchSound db hints 1135 20 a1135 b1135
  have a1175 := batchSound db hints 1155 20 a1155 b1155
  have a1195 := batchSound db hints 1175 20 a1175 b1175
  have a1215 := batchSound db hints 1195 20 a1195 b1195
  have a1235 := batchSound db hints 1215 20 a1215 b1215
  have a1255 := batchSound db hints 1235 20 a1235 b1235
  have a1275 := batchSound db hints 1255 20 a1255 b1255
  have a1295 := batchSound db hints 1275 20 a1275 b1275
  have a1315 := batchSound db hints 1295 20 a1295 b1295
  have a1335 := batchSound db hints 1315 20 a1315 b1315
  have a1355 := batchSound db hints 1335 20 a1335 b1335
  have a1375 := batchSound db hints 1355 20 a1355 b1355
  have a1395 := batchSound db hints 1375 20 a1375 b1375
  have a1415 := batchSound db hints 1395 20 a1395 b1395
  have a1435 := batchSound db hints 1415 20 a1415 b1415
  have a1455 := batchSound db hints 1435 20 a1435 b1435
  have a1475 := batchSound db hints 1455 20 a1455 b1455
  have a1487 := batchSound db hints 1475 12 a1475 b1475
  exact (absurdEmpty (v:=v) (a1487 1486 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect940
