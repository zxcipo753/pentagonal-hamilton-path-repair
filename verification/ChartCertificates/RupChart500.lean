import ChartCertificates.RupChart500Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect500
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b1101 : checkBatch db hints 1101 20 = true := by decide +kernel
private theorem b1121 : checkBatch db hints 1121 20 = true := by decide +kernel
private theorem b1141 : checkBatch db hints 1141 20 = true := by decide +kernel
private theorem b1161 : checkBatch db hints 1161 20 = true := by decide +kernel
private theorem b1181 : checkBatch db hints 1181 20 = true := by decide +kernel
private theorem b1201 : checkBatch db hints 1201 20 = true := by decide +kernel
private theorem b1221 : checkBatch db hints 1221 20 = true := by decide +kernel
private theorem b1241 : checkBatch db hints 1241 20 = true := by decide +kernel
private theorem b1261 : checkBatch db hints 1261 20 = true := by decide +kernel
private theorem b1281 : checkBatch db hints 1281 20 = true := by decide +kernel
private theorem b1301 : checkBatch db hints 1301 20 = true := by decide +kernel
private theorem b1321 : checkBatch db hints 1321 20 = true := by decide +kernel
private theorem b1341 : checkBatch db hints 1341 20 = true := by decide +kernel
private theorem b1361 : checkBatch db hints 1361 20 = true := by decide +kernel
private theorem b1381 : checkBatch db hints 1381 20 = true := by decide +kernel
private theorem b1401 : checkBatch db hints 1401 20 = true := by decide +kernel
private theorem b1421 : checkBatch db hints 1421 20 = true := by decide +kernel
private theorem b1441 : checkBatch db hints 1441 20 = true := by decide +kernel
private theorem b1461 : checkBatch db hints 1461 20 = true := by decide +kernel
private theorem b1481 : checkBatch db hints 1481 20 = true := by decide +kernel
private theorem b1501 : checkBatch db hints 1501 20 = true := by decide +kernel
private theorem b1521 : checkBatch db hints 1521 20 = true := by decide +kernel
private theorem b1541 : checkBatch db hints 1541 20 = true := by decide +kernel
private theorem b1561 : checkBatch db hints 1561 20 = true := by decide +kernel
private theorem b1581 : checkBatch db hints 1581 20 = true := by decide +kernel
private theorem b1601 : checkBatch db hints 1601 20 = true := by decide +kernel
private theorem b1621 : checkBatch db hints 1621 20 = true := by decide +kernel
private theorem b1641 : checkBatch db hints 1641 20 = true := by decide +kernel
private theorem b1661 : checkBatch db hints 1661 20 = true := by decide +kernel
private theorem b1681 : checkBatch db hints 1681 20 = true := by decide +kernel
private theorem b1701 : checkBatch db hints 1701 20 = true := by decide +kernel
private theorem b1721 : checkBatch db hints 1721 20 = true := by decide +kernel
private theorem b1741 : checkBatch db hints 1741 20 = true := by decide +kernel
private theorem b1761 : checkBatch db hints 1761 20 = true := by decide +kernel
private theorem b1781 : checkBatch db hints 1781 20 = true := by decide +kernel
private theorem b1801 : checkBatch db hints 1801 20 = true := by decide +kernel
private theorem b1821 : checkBatch db hints 1821 20 = true := by decide +kernel
private theorem b1841 : checkBatch db hints 1841 20 = true := by decide +kernel
private theorem b1861 : checkBatch db hints 1861 20 = true := by decide +kernel
private theorem b1881 : checkBatch db hints 1881 20 = true := by decide +kernel
private theorem b1901 : checkBatch db hints 1901 20 = true := by decide +kernel
private theorem b1921 : checkBatch db hints 1921 20 = true := by decide +kernel
private theorem b1941 : checkBatch db hints 1941 20 = true := by decide +kernel
private theorem b1961 : checkBatch db hints 1961 20 = true := by decide +kernel
private theorem b1981 : checkBatch db hints 1981 20 = true := by decide +kernel
private theorem b2001 : checkBatch db hints 2001 20 = true := by decide +kernel
private theorem b2021 : checkBatch db hints 2021 20 = true := by decide +kernel
private theorem b2041 : checkBatch db hints 2041 20 = true := by decide +kernel
private theorem b2061 : checkBatch db hints 2061 20 = true := by decide +kernel
private theorem b2081 : checkBatch db hints 2081 20 = true := by decide +kernel
private theorem b2101 : checkBatch db hints 2101 20 = true := by decide +kernel
private theorem b2121 : checkBatch db hints 2121 20 = true := by decide +kernel
private theorem b2141 : checkBatch db hints 2141 20 = true := by decide +kernel
private theorem b2161 : checkBatch db hints 2161 20 = true := by decide +kernel
private theorem b2181 : checkBatch db hints 2181 20 = true := by decide +kernel
private theorem b2201 : checkBatch db hints 2201 20 = true := by decide +kernel
private theorem b2221 : checkBatch db hints 2221 12 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a1101 : ∀ k < 1101, Holds v (db.get k)) : False := by
  have a1121 := batchSound db hints 1101 20 a1101 b1101
  have a1141 := batchSound db hints 1121 20 a1121 b1121
  have a1161 := batchSound db hints 1141 20 a1141 b1141
  have a1181 := batchSound db hints 1161 20 a1161 b1161
  have a1201 := batchSound db hints 1181 20 a1181 b1181
  have a1221 := batchSound db hints 1201 20 a1201 b1201
  have a1241 := batchSound db hints 1221 20 a1221 b1221
  have a1261 := batchSound db hints 1241 20 a1241 b1241
  have a1281 := batchSound db hints 1261 20 a1261 b1261
  have a1301 := batchSound db hints 1281 20 a1281 b1281
  have a1321 := batchSound db hints 1301 20 a1301 b1301
  have a1341 := batchSound db hints 1321 20 a1321 b1321
  have a1361 := batchSound db hints 1341 20 a1341 b1341
  have a1381 := batchSound db hints 1361 20 a1361 b1361
  have a1401 := batchSound db hints 1381 20 a1381 b1381
  have a1421 := batchSound db hints 1401 20 a1401 b1401
  have a1441 := batchSound db hints 1421 20 a1421 b1421
  have a1461 := batchSound db hints 1441 20 a1441 b1441
  have a1481 := batchSound db hints 1461 20 a1461 b1461
  have a1501 := batchSound db hints 1481 20 a1481 b1481
  have a1521 := batchSound db hints 1501 20 a1501 b1501
  have a1541 := batchSound db hints 1521 20 a1521 b1521
  have a1561 := batchSound db hints 1541 20 a1541 b1541
  have a1581 := batchSound db hints 1561 20 a1561 b1561
  have a1601 := batchSound db hints 1581 20 a1581 b1581
  have a1621 := batchSound db hints 1601 20 a1601 b1601
  have a1641 := batchSound db hints 1621 20 a1621 b1621
  have a1661 := batchSound db hints 1641 20 a1641 b1641
  have a1681 := batchSound db hints 1661 20 a1661 b1661
  have a1701 := batchSound db hints 1681 20 a1681 b1681
  have a1721 := batchSound db hints 1701 20 a1701 b1701
  have a1741 := batchSound db hints 1721 20 a1721 b1721
  have a1761 := batchSound db hints 1741 20 a1741 b1741
  have a1781 := batchSound db hints 1761 20 a1761 b1761
  have a1801 := batchSound db hints 1781 20 a1781 b1781
  have a1821 := batchSound db hints 1801 20 a1801 b1801
  have a1841 := batchSound db hints 1821 20 a1821 b1821
  have a1861 := batchSound db hints 1841 20 a1841 b1841
  have a1881 := batchSound db hints 1861 20 a1861 b1861
  have a1901 := batchSound db hints 1881 20 a1881 b1881
  have a1921 := batchSound db hints 1901 20 a1901 b1901
  have a1941 := batchSound db hints 1921 20 a1921 b1921
  have a1961 := batchSound db hints 1941 20 a1941 b1941
  have a1981 := batchSound db hints 1961 20 a1961 b1961
  have a2001 := batchSound db hints 1981 20 a1981 b1981
  have a2021 := batchSound db hints 2001 20 a2001 b2001
  have a2041 := batchSound db hints 2021 20 a2021 b2021
  have a2061 := batchSound db hints 2041 20 a2041 b2041
  have a2081 := batchSound db hints 2061 20 a2061 b2061
  have a2101 := batchSound db hints 2081 20 a2081 b2081
  have a2121 := batchSound db hints 2101 20 a2101 b2101
  have a2141 := batchSound db hints 2121 20 a2121 b2121
  have a2161 := batchSound db hints 2141 20 a2141 b2141
  have a2181 := batchSound db hints 2161 20 a2161 b2161
  have a2201 := batchSound db hints 2181 20 a2181 b2181
  have a2221 := batchSound db hints 2201 20 a2201 b2201
  have a2233 := batchSound db hints 2221 12 a2221 b2221
  exact (absurdEmpty (v:=v) (a2233 2232 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect500
