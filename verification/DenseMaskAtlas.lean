import DenseChartCheck
import DenseMaskCase300
import DenseMaskCase301
import DenseMaskCase302
import DenseMaskCase303
import DenseMaskCase304
import DenseMaskCase340
import DenseMaskCase341
import DenseMaskCase342
import DenseMaskCase343
import DenseMaskCase344
import DenseMaskCase400
import DenseMaskCase401
import DenseMaskCase402
import DenseMaskCase403
import DenseMaskCase404
import DenseMaskCase440
import DenseMaskCase441
import DenseMaskCase442
import DenseMaskCase443
import DenseMaskCase444
import DenseMaskCase500
import DenseMaskCase501
import DenseMaskCase502
import DenseMaskCase503
import DenseMaskCase504
import DenseMaskCase540
import DenseMaskCase541
import DenseMaskCase542
import DenseMaskCase543
import DenseMaskCase544
import DenseMaskCase900
import DenseMaskCase901
import DenseMaskCase902
import DenseMaskCase903
import DenseMaskCase904
import DenseMaskCase940
import DenseMaskCase941
import DenseMaskCase942
import DenseMaskCase943
import DenseMaskCase944

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlas ElevenAtlasCoverage

private theorem certified {r hh e : Nat} (hr : r∈[3,4,5,9]) (hole : hh=0 ∨ hh=4) (endc : e<5) :
    reducedChart r hh e=true := by
  have params : r=3 ∨ r=4 ∨ r=5 ∨ r=9 := by simpa using hr
  have colours : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 := by omega
  rcases params with rfl|rfl|rfl|rfl <;> rcases hole with rfl|rfl <;>
    rcases colours with rfl|rfl|rfl|rfl|rfl
  · exact chart300
  · exact chart301
  · exact chart302
  · exact chart303
  · exact chart304
  · exact chart340
  · exact chart341
  · exact chart342
  · exact chart343
  · exact chart344
  · exact chart400
  · exact chart401
  · exact chart402
  · exact chart403
  · exact chart404
  · exact chart440
  · exact chart441
  · exact chart442
  · exact chart443
  · exact chart444
  · exact chart500
  · exact chart501
  · exact chart502
  · exact chart503
  · exact chart504
  · exact chart540
  · exact chart541
  · exact chart542
  · exact chart543
  · exact chart544
  · exact chart900
  · exact chart901
  · exact chart902
  · exact chart903
  · exact chart904
  · exact chart940
  · exact chart941
  · exact chart942
  · exact chart943
  · exact chart944

/-- All normalized extremal-incidence orders occur in the replay table. -/
theorem dense_membership {r hh d : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (hole : hh=0 ∨ hh=4) (p : Physical r hh 5 P) (last : P.getLast?=some d)
    (hits : Hits r (d%5) P) : ∃code,(pack P,code)∈rows r hh (d%5) :=
  reducedChart_sound hr hole p last hits (certified hr hole (Nat.mod_lt _ (by decide)))

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.dense_membership
