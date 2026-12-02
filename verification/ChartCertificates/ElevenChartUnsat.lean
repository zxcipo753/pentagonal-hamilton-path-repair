import ChartCertificates.RupChart300
import ChartCertificates.Inputs300
import ChartCertificates.RupChart301
import ChartCertificates.Inputs301
import ChartCertificates.RupChart302
import ChartCertificates.Inputs302
import ChartCertificates.RupChart303
import ChartCertificates.Inputs303
import ChartCertificates.RupChart304
import ChartCertificates.Inputs304
import ChartCertificates.RupChart340
import ChartCertificates.Inputs340
import ChartCertificates.RupChart341
import ChartCertificates.Inputs341
import ChartCertificates.RupChart342
import ChartCertificates.Inputs342
import ChartCertificates.RupChart343
import ChartCertificates.Inputs343
import ChartCertificates.RupChart344
import ChartCertificates.Inputs344
import ChartCertificates.RupChart400
import ChartCertificates.Inputs400
import ChartCertificates.RupChart401
import ChartCertificates.Inputs401
import ChartCertificates.RupChart402
import ChartCertificates.Inputs402
import ChartCertificates.RupChart403
import ChartCertificates.Inputs403
import ChartCertificates.RupChart404
import ChartCertificates.Inputs404
import ChartCertificates.RupChart440
import ChartCertificates.Inputs440
import ChartCertificates.RupChart441
import ChartCertificates.Inputs441
import ChartCertificates.RupChart442
import ChartCertificates.Inputs442
import ChartCertificates.RupChart443
import ChartCertificates.Inputs443
import ChartCertificates.RupChart444
import ChartCertificates.Inputs444
import ChartCertificates.RupChart500
import ChartCertificates.Inputs500
import ChartCertificates.RupChart501
import ChartCertificates.Inputs501
import ChartCertificates.RupChart502
import ChartCertificates.Inputs502
import ChartCertificates.RupChart503
import ChartCertificates.Inputs503
import ChartCertificates.RupChart504
import ChartCertificates.Inputs504
import ChartCertificates.RupChart540
import ChartCertificates.Inputs540
import ChartCertificates.RupChart541
import ChartCertificates.Inputs541
import ChartCertificates.RupChart542
import ChartCertificates.Inputs542
import ChartCertificates.RupChart543
import ChartCertificates.Inputs543
import ChartCertificates.RupChart544
import ChartCertificates.Inputs544
import ChartCertificates.RupChart900
import ChartCertificates.Inputs900
import ChartCertificates.RupChart901
import ChartCertificates.Inputs901
import ChartCertificates.RupChart902
import ChartCertificates.Inputs902
import ChartCertificates.RupChart903
import ChartCertificates.Inputs903
import ChartCertificates.RupChart904
import ChartCertificates.Inputs904
import ChartCertificates.RupChart940
import ChartCertificates.Inputs940
import ChartCertificates.RupChart941
import ChartCertificates.Inputs941
import ChartCertificates.RupChart942
import ChartCertificates.Inputs942
import ChartCertificates.RupChart943
import ChartCertificates.Inputs943
import ChartCertificates.RupChart944
import ChartCertificates.Inputs944

namespace CubicTrap.HaarPentagon.ElevenAtlasCoverage
open CubicTrap.ElevenRup Std.Sat

private theorem fromInputs (D : Table) (formula : CNF Nat) (n : Nat)
    (ok : checkInputs D 0 formula=true) (size : formula.length=n)
    (bad : ∀ v, (∀ k < n, Holds v (D.get k)) → False) : formula.Unsat := by
  intro v
  cases sat : formula.eval v with
  | false => rfl
  | true =>
    have proof := initial sat ok
    rw [size] at proof
    exact (bad v proof).elim

/-- Exhaustiveness of the forty normalized charts for four matching colours. -/
theorem all_charts_unsat (r hh miss : Nat) (rr : r=3 ∨ r=4 ∨ r=5 ∨ r=9)
    (h : hh=0 ∨ hh=4) (m : miss<5) :
    (chartCNF r hh miss (ElevenAtlas.atlas r hh miss) (chartCuts r hh miss)).Unsat := by
  have mf : miss=0 ∨ miss=1 ∨ miss=2 ∨ miss=3 ∨ miss=4 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> rcases h with rfl|rfl <;> rcases mf with rfl|rfl|rfl|rfl|rfl
  · exact fromInputs Reflect300.db _ _ Reflect300.sourceCheck Reflect300.sourceSize Reflect300.contradictionFromInputs
  · exact fromInputs Reflect301.db _ _ Reflect301.sourceCheck Reflect301.sourceSize Reflect301.contradictionFromInputs
  · exact fromInputs Reflect302.db _ _ Reflect302.sourceCheck Reflect302.sourceSize Reflect302.contradictionFromInputs
  · exact fromInputs Reflect303.db _ _ Reflect303.sourceCheck Reflect303.sourceSize Reflect303.contradictionFromInputs
  · exact fromInputs Reflect304.db _ _ Reflect304.sourceCheck Reflect304.sourceSize Reflect304.contradictionFromInputs
  · exact fromInputs Reflect340.db _ _ Reflect340.sourceCheck Reflect340.sourceSize Reflect340.contradictionFromInputs
  · exact fromInputs Reflect341.db _ _ Reflect341.sourceCheck Reflect341.sourceSize Reflect341.contradictionFromInputs
  · exact fromInputs Reflect342.db _ _ Reflect342.sourceCheck Reflect342.sourceSize Reflect342.contradictionFromInputs
  · exact fromInputs Reflect343.db _ _ Reflect343.sourceCheck Reflect343.sourceSize Reflect343.contradictionFromInputs
  · exact fromInputs Reflect344.db _ _ Reflect344.sourceCheck Reflect344.sourceSize Reflect344.contradictionFromInputs
  · exact fromInputs Reflect400.db _ _ Reflect400.sourceCheck Reflect400.sourceSize Reflect400.contradictionFromInputs
  · exact fromInputs Reflect401.db _ _ Reflect401.sourceCheck Reflect401.sourceSize Reflect401.contradictionFromInputs
  · exact fromInputs Reflect402.db _ _ Reflect402.sourceCheck Reflect402.sourceSize Reflect402.contradictionFromInputs
  · exact fromInputs Reflect403.db _ _ Reflect403.sourceCheck Reflect403.sourceSize Reflect403.contradictionFromInputs
  · exact fromInputs Reflect404.db _ _ Reflect404.sourceCheck Reflect404.sourceSize Reflect404.contradictionFromInputs
  · exact fromInputs Reflect440.db _ _ Reflect440.sourceCheck Reflect440.sourceSize Reflect440.contradictionFromInputs
  · exact fromInputs Reflect441.db _ _ Reflect441.sourceCheck Reflect441.sourceSize Reflect441.contradictionFromInputs
  · exact fromInputs Reflect442.db _ _ Reflect442.sourceCheck Reflect442.sourceSize Reflect442.contradictionFromInputs
  · exact fromInputs Reflect443.db _ _ Reflect443.sourceCheck Reflect443.sourceSize Reflect443.contradictionFromInputs
  · exact fromInputs Reflect444.db _ _ Reflect444.sourceCheck Reflect444.sourceSize Reflect444.contradictionFromInputs
  · exact fromInputs Reflect500.db _ _ Reflect500.sourceCheck Reflect500.sourceSize Reflect500.contradictionFromInputs
  · exact fromInputs Reflect501.db _ _ Reflect501.sourceCheck Reflect501.sourceSize Reflect501.contradictionFromInputs
  · exact fromInputs Reflect502.db _ _ Reflect502.sourceCheck Reflect502.sourceSize Reflect502.contradictionFromInputs
  · exact fromInputs Reflect503.db _ _ Reflect503.sourceCheck Reflect503.sourceSize Reflect503.contradictionFromInputs
  · exact fromInputs Reflect504.db _ _ Reflect504.sourceCheck Reflect504.sourceSize Reflect504.contradictionFromInputs
  · exact fromInputs Reflect540.db _ _ Reflect540.sourceCheck Reflect540.sourceSize Reflect540.contradictionFromInputs
  · exact fromInputs Reflect541.db _ _ Reflect541.sourceCheck Reflect541.sourceSize Reflect541.contradictionFromInputs
  · exact fromInputs Reflect542.db _ _ Reflect542.sourceCheck Reflect542.sourceSize Reflect542.contradictionFromInputs
  · exact fromInputs Reflect543.db _ _ Reflect543.sourceCheck Reflect543.sourceSize Reflect543.contradictionFromInputs
  · exact fromInputs Reflect544.db _ _ Reflect544.sourceCheck Reflect544.sourceSize Reflect544.contradictionFromInputs
  · exact fromInputs Reflect900.db _ _ Reflect900.sourceCheck Reflect900.sourceSize Reflect900.contradictionFromInputs
  · exact fromInputs Reflect901.db _ _ Reflect901.sourceCheck Reflect901.sourceSize Reflect901.contradictionFromInputs
  · exact fromInputs Reflect902.db _ _ Reflect902.sourceCheck Reflect902.sourceSize Reflect902.contradictionFromInputs
  · exact fromInputs Reflect903.db _ _ Reflect903.sourceCheck Reflect903.sourceSize Reflect903.contradictionFromInputs
  · exact fromInputs Reflect904.db _ _ Reflect904.sourceCheck Reflect904.sourceSize Reflect904.contradictionFromInputs
  · exact fromInputs Reflect940.db _ _ Reflect940.sourceCheck Reflect940.sourceSize Reflect940.contradictionFromInputs
  · exact fromInputs Reflect941.db _ _ Reflect941.sourceCheck Reflect941.sourceSize Reflect941.contradictionFromInputs
  · exact fromInputs Reflect942.db _ _ Reflect942.sourceCheck Reflect942.sourceSize Reflect942.contradictionFromInputs
  · exact fromInputs Reflect943.db _ _ Reflect943.sourceCheck Reflect943.sourceSize Reflect943.contradictionFromInputs
  · exact fromInputs Reflect944.db _ _ Reflect944.sourceCheck Reflect944.sourceSize Reflect944.contradictionFromInputs

end CubicTrap.HaarPentagon.ElevenAtlasCoverage
