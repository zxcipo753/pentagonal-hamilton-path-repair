import ChartCertificates.RupChart441Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect441
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b1017 : checkBatch db hints 1017 20 = true := by decide +kernel
private theorem b1037 : checkBatch db hints 1037 20 = true := by decide +kernel
private theorem b1057 : checkBatch db hints 1057 20 = true := by decide +kernel
private theorem b1077 : checkBatch db hints 1077 20 = true := by decide +kernel
private theorem b1097 : checkBatch db hints 1097 20 = true := by decide +kernel
private theorem b1117 : checkBatch db hints 1117 20 = true := by decide +kernel
private theorem b1137 : checkBatch db hints 1137 20 = true := by decide +kernel
private theorem b1157 : checkBatch db hints 1157 20 = true := by decide +kernel
private theorem b1177 : checkBatch db hints 1177 20 = true := by decide +kernel
private theorem b1197 : checkBatch db hints 1197 20 = true := by decide +kernel
private theorem b1217 : checkBatch db hints 1217 20 = true := by decide +kernel
private theorem b1237 : checkBatch db hints 1237 20 = true := by decide +kernel
private theorem b1257 : checkBatch db hints 1257 20 = true := by decide +kernel
private theorem b1277 : checkBatch db hints 1277 20 = true := by decide +kernel
private theorem b1297 : checkBatch db hints 1297 20 = true := by decide +kernel
private theorem b1317 : checkBatch db hints 1317 20 = true := by decide +kernel
private theorem b1337 : checkBatch db hints 1337 20 = true := by decide +kernel
private theorem b1357 : checkBatch db hints 1357 20 = true := by decide +kernel
private theorem b1377 : checkBatch db hints 1377 20 = true := by decide +kernel
private theorem b1397 : checkBatch db hints 1397 20 = true := by decide +kernel
private theorem b1417 : checkBatch db hints 1417 20 = true := by decide +kernel
private theorem b1437 : checkBatch db hints 1437 20 = true := by decide +kernel
private theorem b1457 : checkBatch db hints 1457 20 = true := by decide +kernel
private theorem b1477 : checkBatch db hints 1477 20 = true := by decide +kernel
private theorem b1497 : checkBatch db hints 1497 20 = true := by decide +kernel
private theorem b1517 : checkBatch db hints 1517 20 = true := by decide +kernel
private theorem b1537 : checkBatch db hints 1537 20 = true := by decide +kernel
private theorem b1557 : checkBatch db hints 1557 20 = true := by decide +kernel
private theorem b1577 : checkBatch db hints 1577 20 = true := by decide +kernel
private theorem b1597 : checkBatch db hints 1597 20 = true := by decide +kernel
private theorem b1617 : checkBatch db hints 1617 20 = true := by decide +kernel
private theorem b1637 : checkBatch db hints 1637 20 = true := by decide +kernel
private theorem b1657 : checkBatch db hints 1657 20 = true := by decide +kernel
private theorem b1677 : checkBatch db hints 1677 20 = true := by decide +kernel
private theorem b1697 : checkBatch db hints 1697 20 = true := by decide +kernel
private theorem b1717 : checkBatch db hints 1717 20 = true := by decide +kernel
private theorem b1737 : checkBatch db hints 1737 20 = true := by decide +kernel
private theorem b1757 : checkBatch db hints 1757 20 = true := by decide +kernel
private theorem b1777 : checkBatch db hints 1777 20 = true := by decide +kernel
private theorem b1797 : checkBatch db hints 1797 20 = true := by decide +kernel
private theorem b1817 : checkBatch db hints 1817 20 = true := by decide +kernel
private theorem b1837 : checkBatch db hints 1837 9 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a1017 : ∀ k < 1017, Holds v (db.get k)) : False := by
  have a1037 := batchSound db hints 1017 20 a1017 b1017
  have a1057 := batchSound db hints 1037 20 a1037 b1037
  have a1077 := batchSound db hints 1057 20 a1057 b1057
  have a1097 := batchSound db hints 1077 20 a1077 b1077
  have a1117 := batchSound db hints 1097 20 a1097 b1097
  have a1137 := batchSound db hints 1117 20 a1117 b1117
  have a1157 := batchSound db hints 1137 20 a1137 b1137
  have a1177 := batchSound db hints 1157 20 a1157 b1157
  have a1197 := batchSound db hints 1177 20 a1177 b1177
  have a1217 := batchSound db hints 1197 20 a1197 b1197
  have a1237 := batchSound db hints 1217 20 a1217 b1217
  have a1257 := batchSound db hints 1237 20 a1237 b1237
  have a1277 := batchSound db hints 1257 20 a1257 b1257
  have a1297 := batchSound db hints 1277 20 a1277 b1277
  have a1317 := batchSound db hints 1297 20 a1297 b1297
  have a1337 := batchSound db hints 1317 20 a1317 b1317
  have a1357 := batchSound db hints 1337 20 a1337 b1337
  have a1377 := batchSound db hints 1357 20 a1357 b1357
  have a1397 := batchSound db hints 1377 20 a1377 b1377
  have a1417 := batchSound db hints 1397 20 a1397 b1397
  have a1437 := batchSound db hints 1417 20 a1417 b1417
  have a1457 := batchSound db hints 1437 20 a1437 b1437
  have a1477 := batchSound db hints 1457 20 a1457 b1457
  have a1497 := batchSound db hints 1477 20 a1477 b1477
  have a1517 := batchSound db hints 1497 20 a1497 b1497
  have a1537 := batchSound db hints 1517 20 a1517 b1517
  have a1557 := batchSound db hints 1537 20 a1537 b1537
  have a1577 := batchSound db hints 1557 20 a1557 b1557
  have a1597 := batchSound db hints 1577 20 a1577 b1577
  have a1617 := batchSound db hints 1597 20 a1597 b1597
  have a1637 := batchSound db hints 1617 20 a1617 b1617
  have a1657 := batchSound db hints 1637 20 a1637 b1637
  have a1677 := batchSound db hints 1657 20 a1657 b1657
  have a1697 := batchSound db hints 1677 20 a1677 b1677
  have a1717 := batchSound db hints 1697 20 a1697 b1697
  have a1737 := batchSound db hints 1717 20 a1717 b1717
  have a1757 := batchSound db hints 1737 20 a1737 b1737
  have a1777 := batchSound db hints 1757 20 a1757 b1757
  have a1797 := batchSound db hints 1777 20 a1777 b1777
  have a1817 := batchSound db hints 1797 20 a1797 b1797
  have a1837 := batchSound db hints 1817 20 a1817 b1817
  have a1846 := batchSound db hints 1837 9 a1837 b1837
  exact (absurdEmpty (v:=v) (a1846 1845 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect441
