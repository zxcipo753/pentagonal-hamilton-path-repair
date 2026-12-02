import DenseLabelRims
import DenseRimModel
namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Alternating
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem from ElevenAtlasCoverage
open scoped Classical

private theorem link_match {r absent : Nat} {P : List Nat}
    (bits : ∀x,x<110 → (hasMatch r absent x=true ↔ Used r P x)) (x : Nat) (bound : x<110) :
    hasMatch r absent x=decide (Uses P x (step r x 2)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (bits x bound).trans label_uses.symm

private theorem block_constraints {r hh d absent : Nat} {P : List Nat}
    (hr : r∈[3,4,5,9]) (p : Physical r hh 5 P) (last : P.getLast?=some d)
    (bits : ∀x,x<110 → (hasMatch r absent x=true ↔ Used r P x))
    (b : Nat) (bb : b<22) :
    ∃ w : Fin 32, (∀i : Fin 5, let x:=5*b+i.val
      (w.val.testBit ((i.val+4)%5)=decide (Uses P x (step r x 0))) ∧
      (w.val.testBit i.val=decide (Uses P x (step r x 1)))) ∧
      ∀i : Fin 5, let x:=5*b+i.val
        (w.val.testBit ((i.val+4)%5)).toNat+(w.val.testBit i.val).toNat+(hasMatch r absent x).toNat =
        if x=hole r hh then 0 else if x=0 ∨ x=d then 1 else 2 := by
  obtain ⟨w,ok⟩ := physical_rim_mask r b P
  refine ⟨w,ok,fun i=>?_⟩
  dsimp only
  have bound : 5*b+i.val<110 := by omega
  rw [(ok i).1,(ok i).2,link_match bits _ bound]
  exact local_label_degree hr p last _ bound
theorem compatible_rim_exists {r hh d absent : Nat} {P : List Nat}
    (hr : r∈[3,4,5,9]) (p : Physical r hh 5 P) (last : P.getLast?=some d)
    (bits : ∀x,x<110 → (hasMatch r absent x=true ↔ Used r P x))
    (b : Nat) (bb : b<22) : ∃w,w<32 ∧ rimOK r hh d absent b w=true := by
  obtain ⟨w,_,deg⟩ := block_constraints hr p last bits b bb
  refine ⟨w.val,w.isLt,List.all_eq_true.mpr ?_⟩
  intro i hi
  exact beq_iff_eq.mpr (deg ⟨i,List.mem_range.mp hi⟩)

/-- An actual physical path selects one consistent word on each pentagon,
so its arcs survive the local rim filter. -/
theorem follows_allowed {r hh d absent : Nat} {P : List Nat}
    (hr : r∈[3,4,5,9]) (p : Physical r hh 5 P) (last : P.getLast?=some d)
    (bits : ∀x,x<110 → (hasMatch r absent x=true ↔ Used r P x))
    {x y : Nat} (f : Follows P x y) : allowed r hh d absent x y=true := by
  classical
  have small := ((p.span _).mp (CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem f).1).1
  let b:=x/5
  let i : Fin 5 := ⟨x%5,Nat.mod_lt _ (by decide)⟩
  have val : 5*b+i.val=x := by dsimp [b,i]; omega
  obtain ⟨w,actual,deg⟩ := block_constraints hr p last bits b (by dsimp [b]; omega)
  have ww := actual i
  dsimp only at ww
  rw [val] at ww
  have fs : Uses P x y := label_uses.mpr (.inl f)
  have dirs : y=step r x 0 ∨ y=step r x 1 ∨ y=step r x 2 := by simpa [nbhd] using p.legal x y f
  have ok : rimOK r hh d absent b w.val=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj5 := List.mem_range.mp hj
    exact beq_iff_eq.mpr (deg ⟨j,hj5⟩)
  by_cases matched : y=step r x 2
  · subst y
    exact (if_pos rfl).trans ((bits _ small).mpr (.inl f))
  rw [allowed,if_neg matched,List.any_eq_true]
  refine ⟨w.val,List.mem_range.mpr w.isLt,?_⟩
  change rimOK r hh d absent (x/5) w.val=true at ok
  simp only [ok,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rcases dirs with rfl|rfl|bad
  · exact .inl ⟨rfl,ww.1.trans (decide_eq_true fs)⟩
  · exact .inr ⟨rfl,ww.2.trans (decide_eq_true fs)⟩
  · exact (matched bad).elim

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.compatible_rim_exists
#print axioms CubicTrap.HaarPentagon.DenseEleven.follows_allowed
