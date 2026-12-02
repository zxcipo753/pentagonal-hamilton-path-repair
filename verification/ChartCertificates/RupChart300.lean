import ChartCertificates.RupChart300Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect300
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b1131 : checkBatch db hints 1131 20 = true := by decide +kernel
private theorem b1151 : checkBatch db hints 1151 20 = true := by decide +kernel
private theorem b1171 : checkBatch db hints 1171 20 = true := by decide +kernel
private theorem b1191 : checkBatch db hints 1191 20 = true := by decide +kernel
private theorem b1211 : checkBatch db hints 1211 20 = true := by decide +kernel
private theorem b1231 : checkBatch db hints 1231 20 = true := by decide +kernel
private theorem b1251 : checkBatch db hints 1251 20 = true := by decide +kernel
private theorem b1271 : checkBatch db hints 1271 20 = true := by decide +kernel
private theorem b1291 : checkBatch db hints 1291 20 = true := by decide +kernel
private theorem b1311 : checkBatch db hints 1311 20 = true := by decide +kernel
private theorem b1331 : checkBatch db hints 1331 20 = true := by decide +kernel
private theorem b1351 : checkBatch db hints 1351 20 = true := by decide +kernel
private theorem b1371 : checkBatch db hints 1371 20 = true := by decide +kernel
private theorem b1391 : checkBatch db hints 1391 20 = true := by decide +kernel
private theorem b1411 : checkBatch db hints 1411 20 = true := by decide +kernel
private theorem b1431 : checkBatch db hints 1431 20 = true := by decide +kernel
private theorem b1451 : checkBatch db hints 1451 20 = true := by decide +kernel
private theorem b1471 : checkBatch db hints 1471 20 = true := by decide +kernel
private theorem b1491 : checkBatch db hints 1491 20 = true := by decide +kernel
private theorem b1511 : checkBatch db hints 1511 20 = true := by decide +kernel
private theorem b1531 : checkBatch db hints 1531 20 = true := by decide +kernel
private theorem b1551 : checkBatch db hints 1551 20 = true := by decide +kernel
private theorem b1571 : checkBatch db hints 1571 20 = true := by decide +kernel
private theorem b1591 : checkBatch db hints 1591 20 = true := by decide +kernel
private theorem b1611 : checkBatch db hints 1611 20 = true := by decide +kernel
private theorem b1631 : checkBatch db hints 1631 20 = true := by decide +kernel
private theorem b1651 : checkBatch db hints 1651 20 = true := by decide +kernel
private theorem b1671 : checkBatch db hints 1671 20 = true := by decide +kernel
private theorem b1691 : checkBatch db hints 1691 20 = true := by decide +kernel
private theorem b1711 : checkBatch db hints 1711 20 = true := by decide +kernel
private theorem b1731 : checkBatch db hints 1731 20 = true := by decide +kernel
private theorem b1751 : checkBatch db hints 1751 20 = true := by decide +kernel
private theorem b1771 : checkBatch db hints 1771 20 = true := by decide +kernel
private theorem b1791 : checkBatch db hints 1791 20 = true := by decide +kernel
private theorem b1811 : checkBatch db hints 1811 20 = true := by decide +kernel
private theorem b1831 : checkBatch db hints 1831 20 = true := by decide +kernel
private theorem b1851 : checkBatch db hints 1851 20 = true := by decide +kernel
private theorem b1871 : checkBatch db hints 1871 20 = true := by decide +kernel
private theorem b1891 : checkBatch db hints 1891 20 = true := by decide +kernel
private theorem b1911 : checkBatch db hints 1911 20 = true := by decide +kernel
private theorem b1931 : checkBatch db hints 1931 20 = true := by decide +kernel
private theorem b1951 : checkBatch db hints 1951 20 = true := by decide +kernel
private theorem b1971 : checkBatch db hints 1971 20 = true := by decide +kernel
private theorem b1991 : checkBatch db hints 1991 20 = true := by decide +kernel
private theorem b2011 : checkBatch db hints 2011 20 = true := by decide +kernel
private theorem b2031 : checkBatch db hints 2031 20 = true := by decide +kernel
private theorem b2051 : checkBatch db hints 2051 20 = true := by decide +kernel
private theorem b2071 : checkBatch db hints 2071 20 = true := by decide +kernel
private theorem b2091 : checkBatch db hints 2091 20 = true := by decide +kernel
private theorem b2111 : checkBatch db hints 2111 20 = true := by decide +kernel
private theorem b2131 : checkBatch db hints 2131 20 = true := by decide +kernel
private theorem b2151 : checkBatch db hints 2151 20 = true := by decide +kernel
private theorem b2171 : checkBatch db hints 2171 20 = true := by decide +kernel
private theorem b2191 : checkBatch db hints 2191 20 = true := by decide +kernel
private theorem b2211 : checkBatch db hints 2211 20 = true := by decide +kernel
private theorem b2231 : checkBatch db hints 2231 20 = true := by decide +kernel
private theorem b2251 : checkBatch db hints 2251 20 = true := by decide +kernel
private theorem b2271 : checkBatch db hints 2271 20 = true := by decide +kernel
private theorem b2291 : checkBatch db hints 2291 20 = true := by decide +kernel
private theorem b2311 : checkBatch db hints 2311 20 = true := by decide +kernel
private theorem b2331 : checkBatch db hints 2331 20 = true := by decide +kernel
private theorem b2351 : checkBatch db hints 2351 20 = true := by decide +kernel
private theorem b2371 : checkBatch db hints 2371 20 = true := by decide +kernel
private theorem b2391 : checkBatch db hints 2391 20 = true := by decide +kernel
private theorem b2411 : checkBatch db hints 2411 20 = true := by decide +kernel
private theorem b2431 : checkBatch db hints 2431 20 = true := by decide +kernel
private theorem b2451 : checkBatch db hints 2451 20 = true := by decide +kernel
private theorem b2471 : checkBatch db hints 2471 20 = true := by decide +kernel
private theorem b2491 : checkBatch db hints 2491 20 = true := by decide +kernel
private theorem b2511 : checkBatch db hints 2511 20 = true := by decide +kernel
private theorem b2531 : checkBatch db hints 2531 4 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a1131 : ∀ k < 1131, Holds v (db.get k)) : False := by
  have a1151 := batchSound db hints 1131 20 a1131 b1131
  have a1171 := batchSound db hints 1151 20 a1151 b1151
  have a1191 := batchSound db hints 1171 20 a1171 b1171
  have a1211 := batchSound db hints 1191 20 a1191 b1191
  have a1231 := batchSound db hints 1211 20 a1211 b1211
  have a1251 := batchSound db hints 1231 20 a1231 b1231
  have a1271 := batchSound db hints 1251 20 a1251 b1251
  have a1291 := batchSound db hints 1271 20 a1271 b1271
  have a1311 := batchSound db hints 1291 20 a1291 b1291
  have a1331 := batchSound db hints 1311 20 a1311 b1311
  have a1351 := batchSound db hints 1331 20 a1331 b1331
  have a1371 := batchSound db hints 1351 20 a1351 b1351
  have a1391 := batchSound db hints 1371 20 a1371 b1371
  have a1411 := batchSound db hints 1391 20 a1391 b1391
  have a1431 := batchSound db hints 1411 20 a1411 b1411
  have a1451 := batchSound db hints 1431 20 a1431 b1431
  have a1471 := batchSound db hints 1451 20 a1451 b1451
  have a1491 := batchSound db hints 1471 20 a1471 b1471
  have a1511 := batchSound db hints 1491 20 a1491 b1491
  have a1531 := batchSound db hints 1511 20 a1511 b1511
  have a1551 := batchSound db hints 1531 20 a1531 b1531
  have a1571 := batchSound db hints 1551 20 a1551 b1551
  have a1591 := batchSound db hints 1571 20 a1571 b1571
  have a1611 := batchSound db hints 1591 20 a1591 b1591
  have a1631 := batchSound db hints 1611 20 a1611 b1611
  have a1651 := batchSound db hints 1631 20 a1631 b1631
  have a1671 := batchSound db hints 1651 20 a1651 b1651
  have a1691 := batchSound db hints 1671 20 a1671 b1671
  have a1711 := batchSound db hints 1691 20 a1691 b1691
  have a1731 := batchSound db hints 1711 20 a1711 b1711
  have a1751 := batchSound db hints 1731 20 a1731 b1731
  have a1771 := batchSound db hints 1751 20 a1751 b1751
  have a1791 := batchSound db hints 1771 20 a1771 b1771
  have a1811 := batchSound db hints 1791 20 a1791 b1791
  have a1831 := batchSound db hints 1811 20 a1811 b1811
  have a1851 := batchSound db hints 1831 20 a1831 b1831
  have a1871 := batchSound db hints 1851 20 a1851 b1851
  have a1891 := batchSound db hints 1871 20 a1871 b1871
  have a1911 := batchSound db hints 1891 20 a1891 b1891
  have a1931 := batchSound db hints 1911 20 a1911 b1911
  have a1951 := batchSound db hints 1931 20 a1931 b1931
  have a1971 := batchSound db hints 1951 20 a1951 b1951
  have a1991 := batchSound db hints 1971 20 a1971 b1971
  have a2011 := batchSound db hints 1991 20 a1991 b1991
  have a2031 := batchSound db hints 2011 20 a2011 b2011
  have a2051 := batchSound db hints 2031 20 a2031 b2031
  have a2071 := batchSound db hints 2051 20 a2051 b2051
  have a2091 := batchSound db hints 2071 20 a2071 b2071
  have a2111 := batchSound db hints 2091 20 a2091 b2091
  have a2131 := batchSound db hints 2111 20 a2111 b2111
  have a2151 := batchSound db hints 2131 20 a2131 b2131
  have a2171 := batchSound db hints 2151 20 a2151 b2151
  have a2191 := batchSound db hints 2171 20 a2171 b2171
  have a2211 := batchSound db hints 2191 20 a2191 b2191
  have a2231 := batchSound db hints 2211 20 a2211 b2211
  have a2251 := batchSound db hints 2231 20 a2231 b2231
  have a2271 := batchSound db hints 2251 20 a2251 b2251
  have a2291 := batchSound db hints 2271 20 a2271 b2271
  have a2311 := batchSound db hints 2291 20 a2291 b2291
  have a2331 := batchSound db hints 2311 20 a2311 b2311
  have a2351 := batchSound db hints 2331 20 a2331 b2331
  have a2371 := batchSound db hints 2351 20 a2351 b2351
  have a2391 := batchSound db hints 2371 20 a2371 b2371
  have a2411 := batchSound db hints 2391 20 a2391 b2391
  have a2431 := batchSound db hints 2411 20 a2411 b2411
  have a2451 := batchSound db hints 2431 20 a2431 b2431
  have a2471 := batchSound db hints 2451 20 a2451 b2451
  have a2491 := batchSound db hints 2471 20 a2471 b2471
  have a2511 := batchSound db hints 2491 20 a2491 b2491
  have a2531 := batchSound db hints 2511 20 a2511 b2511
  have a2535 := batchSound db hints 2531 4 a2531 b2531
  exact (absurdEmpty (v:=v) (a2535 2534 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect300
