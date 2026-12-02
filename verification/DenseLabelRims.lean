import DenseLabelDegrees

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Alternating
open private CubicTrap.HaarPentagon.Isolated.encode from MaskPath
open scoped Classical

/-- A single rim mask describes both incident rim edges at every port. -/
theorem physical_rim_mask (r b : Nat) (P : List Nat) :
    ∃w : Fin 32, ∀i : Fin 5,
      let x := 5*b+i.val
      (w.val.testBit ((i.val+4)%5)=decide (Uses P x (step r x 0))) ∧
      (w.val.testBit i.val=decide (Uses P x (step r x 1))) := by
  classical
  let X (i : Fin 5) := 5*b+i.val
  let f (i : Fin 5) := decide (Uses P (X i) (X (i+1)))
  obtain ⟨w,hw⟩ := CubicTrap.HaarPentagon.Isolated.encode f
  have up (i : Fin 5) : step r (X i) 1=X (i+1) := by
    have dd : (5*b+i.val)/5=b := by omega
    have mm : (5*b+i.val)%5=i.val := by omega
    change step r (5*b+i.val) 1=5*b+((i.val+1)%5)
    simp [step,dd,mm]
  have dn (i : Fin 5) : step r (X i) 0=X (i-1) := by
    have dd : (5*b+i.val)/5=b := by omega
    have mm : (5*b+i.val)%5=i.val := by omega
    have diff : (i-1).val=(i.val+4)%5 := (show ∀j : Fin 5,(j-1).val=(j.val+4)%5 by decide) i
    change step r (5*b+i.val) 0=5*b+(i-1).val
    simp [step,dd,mm,diff]
  refine ⟨w,fun i=>?_⟩
  change (w.val.testBit ((i.val+4)%5)=decide (Uses P (X i) (step r (X i) 0))) ∧
    (w.val.testBit i.val=decide (Uses P (X i) (step r (X i) 1)))
  rw [dn,up]
  have diff : (i-1).val=(i.val+4)%5 := (show ∀j : Fin 5,(j-1).val=(j.val+4)%5 by decide) i
  rw [←diff]
  refine ⟨?_,hw i⟩
  have prev := hw (i-1)
  change w.val.testBit (i-1).val=decide (Uses P (X (i-1)) (X (i-1+1))) at prev
  rw [sub_add_cancel,show (Uses P (X (i-1)) (X i))=(Uses P (X i) (X (i-1))) from propext ⟨uses_symm,uses_symm⟩] at prev
  exact prev

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.physical_rim_mask
