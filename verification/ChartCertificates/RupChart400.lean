import ChartCertificates.RupChart400Data
namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect400
open CubicTrap.ElevenRup
open Std.Sat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem b1050 : checkBatch db hints 1050 20 = true := by decide +kernel
private theorem b1070 : checkBatch db hints 1070 20 = true := by decide +kernel
private theorem b1090 : checkBatch db hints 1090 20 = true := by decide +kernel
private theorem b1110 : checkBatch db hints 1110 20 = true := by decide +kernel
private theorem b1130 : checkBatch db hints 1130 20 = true := by decide +kernel
private theorem b1150 : checkBatch db hints 1150 20 = true := by decide +kernel
private theorem b1170 : checkBatch db hints 1170 20 = true := by decide +kernel
private theorem b1190 : checkBatch db hints 1190 20 = true := by decide +kernel
private theorem b1210 : checkBatch db hints 1210 20 = true := by decide +kernel
private theorem b1230 : checkBatch db hints 1230 20 = true := by decide +kernel
private theorem b1250 : checkBatch db hints 1250 20 = true := by decide +kernel
private theorem b1270 : checkBatch db hints 1270 20 = true := by decide +kernel
private theorem b1290 : checkBatch db hints 1290 20 = true := by decide +kernel
private theorem b1310 : checkBatch db hints 1310 20 = true := by decide +kernel
private theorem b1330 : checkBatch db hints 1330 20 = true := by decide +kernel
private theorem b1350 : checkBatch db hints 1350 20 = true := by decide +kernel
private theorem b1370 : checkBatch db hints 1370 20 = true := by decide +kernel
private theorem b1390 : checkBatch db hints 1390 20 = true := by decide +kernel
private theorem b1410 : checkBatch db hints 1410 20 = true := by decide +kernel
private theorem b1430 : checkBatch db hints 1430 20 = true := by decide +kernel
private theorem b1450 : checkBatch db hints 1450 20 = true := by decide +kernel
private theorem b1470 : checkBatch db hints 1470 20 = true := by decide +kernel
private theorem b1490 : checkBatch db hints 1490 20 = true := by decide +kernel
private theorem b1510 : checkBatch db hints 1510 20 = true := by decide +kernel
private theorem b1530 : checkBatch db hints 1530 20 = true := by decide +kernel
private theorem b1550 : checkBatch db hints 1550 20 = true := by decide +kernel
private theorem b1570 : checkBatch db hints 1570 20 = true := by decide +kernel
private theorem b1590 : checkBatch db hints 1590 20 = true := by decide +kernel
private theorem b1610 : checkBatch db hints 1610 20 = true := by decide +kernel
private theorem b1630 : checkBatch db hints 1630 20 = true := by decide +kernel
private theorem b1650 : checkBatch db hints 1650 20 = true := by decide +kernel
private theorem b1670 : checkBatch db hints 1670 20 = true := by decide +kernel
private theorem b1690 : checkBatch db hints 1690 20 = true := by decide +kernel
private theorem b1710 : checkBatch db hints 1710 20 = true := by decide +kernel
private theorem b1730 : checkBatch db hints 1730 20 = true := by decide +kernel
private theorem b1750 : checkBatch db hints 1750 20 = true := by decide +kernel
private theorem b1770 : checkBatch db hints 1770 20 = true := by decide +kernel
private theorem b1790 : checkBatch db hints 1790 20 = true := by decide +kernel
private theorem b1810 : checkBatch db hints 1810 20 = true := by decide +kernel
private theorem b1830 : checkBatch db hints 1830 20 = true := by decide +kernel
private theorem b1850 : checkBatch db hints 1850 20 = true := by decide +kernel
private theorem b1870 : checkBatch db hints 1870 20 = true := by decide +kernel
private theorem b1890 : checkBatch db hints 1890 20 = true := by decide +kernel
private theorem b1910 : checkBatch db hints 1910 20 = true := by decide +kernel
private theorem b1930 : checkBatch db hints 1930 20 = true := by decide +kernel
private theorem b1950 : checkBatch db hints 1950 20 = true := by decide +kernel
private theorem b1970 : checkBatch db hints 1970 20 = true := by decide +kernel
private theorem b1990 : checkBatch db hints 1990 20 = true := by decide +kernel
private theorem b2010 : checkBatch db hints 2010 20 = true := by decide +kernel
private theorem b2030 : checkBatch db hints 2030 20 = true := by decide +kernel
private theorem b2050 : checkBatch db hints 2050 20 = true := by decide +kernel
private theorem b2070 : checkBatch db hints 2070 20 = true := by decide +kernel
private theorem b2090 : checkBatch db hints 2090 20 = true := by decide +kernel
private theorem b2110 : checkBatch db hints 2110 20 = true := by decide +kernel
private theorem b2130 : checkBatch db hints 2130 20 = true := by decide +kernel
private theorem b2150 : checkBatch db hints 2150 20 = true := by decide +kernel
private theorem b2170 : checkBatch db hints 2170 20 = true := by decide +kernel
private theorem b2190 : checkBatch db hints 2190 20 = true := by decide +kernel
private theorem b2210 : checkBatch db hints 2210 20 = true := by decide +kernel
private theorem b2230 : checkBatch db hints 2230 20 = true := by decide +kernel
private theorem b2250 : checkBatch db hints 2250 17 = true := by decide +kernel

theorem contradictionFromInputs (v : Nat→Bool) (a1050 : ∀ k < 1050, Holds v (db.get k)) : False := by
  have a1070 := batchSound db hints 1050 20 a1050 b1050
  have a1090 := batchSound db hints 1070 20 a1070 b1070
  have a1110 := batchSound db hints 1090 20 a1090 b1090
  have a1130 := batchSound db hints 1110 20 a1110 b1110
  have a1150 := batchSound db hints 1130 20 a1130 b1130
  have a1170 := batchSound db hints 1150 20 a1150 b1150
  have a1190 := batchSound db hints 1170 20 a1170 b1170
  have a1210 := batchSound db hints 1190 20 a1190 b1190
  have a1230 := batchSound db hints 1210 20 a1210 b1210
  have a1250 := batchSound db hints 1230 20 a1230 b1230
  have a1270 := batchSound db hints 1250 20 a1250 b1250
  have a1290 := batchSound db hints 1270 20 a1270 b1270
  have a1310 := batchSound db hints 1290 20 a1290 b1290
  have a1330 := batchSound db hints 1310 20 a1310 b1310
  have a1350 := batchSound db hints 1330 20 a1330 b1330
  have a1370 := batchSound db hints 1350 20 a1350 b1350
  have a1390 := batchSound db hints 1370 20 a1370 b1370
  have a1410 := batchSound db hints 1390 20 a1390 b1390
  have a1430 := batchSound db hints 1410 20 a1410 b1410
  have a1450 := batchSound db hints 1430 20 a1430 b1430
  have a1470 := batchSound db hints 1450 20 a1450 b1450
  have a1490 := batchSound db hints 1470 20 a1470 b1470
  have a1510 := batchSound db hints 1490 20 a1490 b1490
  have a1530 := batchSound db hints 1510 20 a1510 b1510
  have a1550 := batchSound db hints 1530 20 a1530 b1530
  have a1570 := batchSound db hints 1550 20 a1550 b1550
  have a1590 := batchSound db hints 1570 20 a1570 b1570
  have a1610 := batchSound db hints 1590 20 a1590 b1590
  have a1630 := batchSound db hints 1610 20 a1610 b1610
  have a1650 := batchSound db hints 1630 20 a1630 b1630
  have a1670 := batchSound db hints 1650 20 a1650 b1650
  have a1690 := batchSound db hints 1670 20 a1670 b1670
  have a1710 := batchSound db hints 1690 20 a1690 b1690
  have a1730 := batchSound db hints 1710 20 a1710 b1710
  have a1750 := batchSound db hints 1730 20 a1730 b1730
  have a1770 := batchSound db hints 1750 20 a1750 b1750
  have a1790 := batchSound db hints 1770 20 a1770 b1770
  have a1810 := batchSound db hints 1790 20 a1790 b1790
  have a1830 := batchSound db hints 1810 20 a1810 b1810
  have a1850 := batchSound db hints 1830 20 a1830 b1830
  have a1870 := batchSound db hints 1850 20 a1850 b1850
  have a1890 := batchSound db hints 1870 20 a1870 b1870
  have a1910 := batchSound db hints 1890 20 a1890 b1890
  have a1930 := batchSound db hints 1910 20 a1910 b1910
  have a1950 := batchSound db hints 1930 20 a1930 b1930
  have a1970 := batchSound db hints 1950 20 a1950 b1950
  have a1990 := batchSound db hints 1970 20 a1970 b1970
  have a2010 := batchSound db hints 1990 20 a1990 b1990
  have a2030 := batchSound db hints 2010 20 a2010 b2010
  have a2050 := batchSound db hints 2030 20 a2030 b2030
  have a2070 := batchSound db hints 2050 20 a2050 b2050
  have a2090 := batchSound db hints 2070 20 a2070 b2070
  have a2110 := batchSound db hints 2090 20 a2090 b2090
  have a2130 := batchSound db hints 2110 20 a2110 b2110
  have a2150 := batchSound db hints 2130 20 a2130 b2130
  have a2170 := batchSound db hints 2150 20 a2150 b2150
  have a2190 := batchSound db hints 2170 20 a2170 b2170
  have a2210 := batchSound db hints 2190 20 a2190 b2190
  have a2230 := batchSound db hints 2210 20 a2210 b2210
  have a2250 := batchSound db hints 2230 20 a2230 b2230
  have a2267 := batchSound db hints 2250 17 a2250 b2250
  exact (absurdEmpty (v:=v) (a2267 2266 (by decide)))
end CubicTrap.HaarPentagon.ElevenAtlasCoverage.Reflect400
