import DenseElevenConditions
import MaskPath

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_mem
  CubicTrap.HaarPentagon.ElevenAtlasCoverage.neighbor_data from ElevenAtlasCoverage
open private CubicTrap.Alternating.peel_uses from LadderDegree
open private CubicTrap.HaarPentagon.Isolated.at_least_one from MaskPath
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
open scoped Classical

theorem label_uses {P : List Nat} {x y : Nat} :
    Uses P x y ↔ Follows P x y ∨ Follows P y x := by
  induction P with
  | nil => simp [Follows,Uses,edges]
  | cons a T ih =>
    cases T with
    | nil => simp [Follows,Uses,edges]
    | cons b T =>
      rw [CubicTrap.Alternating.peel_uses, CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons,
        CubicTrap.HaarPentagon.ElevenAtlasCoverage.fol_cons,ih]
      tauto

theorem local_label_degree {r hh d miss : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (p : Physical r hh miss P) (last : P.getLast?=some d) (v : Nat) (small : v<110) :
    (decide (Uses P v (step r v 0))).toNat + (decide (Uses P v (step r v 1))).toNat +
    (decide (Uses P v (step r v 2))).toNat =
    if v=hole r hh then 0 else if v=0 ∨ v=d then 1 else 2 := by
  classical
  let a:=step r v 0
  let b:=step r v 1
  let c:=step r v 2
  change (decide (Uses P v a)).toNat + (decide (Uses P v b)).toNat + (decide (Uses P v c)).toNat = _
  have nd:=p.nodup
  have near:=CubicTrap.HaarPentagon.ElevenAtlasCoverage.neighbor_data hr small
  have ds : a≠b ∧ a≠c ∧ b≠c := by simpa [a,b,c,nbhd,and_assoc] using near.1
  have only (x : Nat) (h : Uses P v x) : x=a ∨ x=b ∨ x=c := by
    have n : x∈nbhd r v := by
      rcases label_uses.mp h with f|f
      · exact p.legal _ _ f
      · exact (CubicTrap.HaarPentagon.ElevenAtlasCoverage.neighbor_data hr
          ((p.span x).mp (uses_mem_right h)).1).2 v (p.legal _ _ f)
    simpa [nbhd,a,b,c] using n
  have atEnd : IsEnd P v ↔ v=0 ∨ v=d := by
    simp [IsEnd, p.head,last,eq_comm]
  by_cases hole : v=hole r hh
  · have nil (x) : ¬Uses P v x := fun used => ((p.span _).mp (uses_mem used)).2 hole
    rw [if_pos hole]
    simp [nil a,nil b,nil c]
  have notThree : ¬(Uses P v a ∧ Uses P v b ∧ Uses P v c) := by
    rintro ⟨u,w,z⟩
    exact (neighbors_of_two nd ds.1 u w z).elim ds.2.1.symm ds.2.2.symm
  rw [if_neg hole]
  have plen:=p.size
  by_cases ep : IsEnd P v
  · rw [if_pos (atEnd.mp ep)]
    obtain ⟨x,hx⟩ := CubicTrap.HaarPentagon.Isolated.at_least_one nd (by omega : 2≤P.length) ep
    have any : Uses P v a ∨ Uses P v b ∨ Uses P v c :=
      (only x hx).elim (fun eqv => .inl (eqv ▸ hx))
        (fun q => q.elim (fun eqv => .inr (.inl (eqv ▸ hx))) (fun eqv => .inr (.inr (eqv ▸ hx))))
    have noab := fun u w => CubicTrap.PentagonFactor.impossible_end nd ds.1 u w ep
    have noac := fun u w => CubicTrap.PentagonFactor.impossible_end nd ds.2.1 u w ep
    have nobc := fun u w => CubicTrap.PentagonFactor.impossible_end nd ds.2.2 u w ep
    by_cases u : Uses P v a <;> by_cases w : Uses P v b <;> by_cases z : Uses P v c <;> simp_all
  · rw [if_neg (fun h=> ep (atEnd.mpr h))]
    obtain ⟨x,y,ne,hx,hy⟩ := interior_two nd ((p.span _).mpr ⟨small,hole⟩) (fun hd=> ep (.inl hd)) (fun tl=> ep (.inr tl))
    have two : (Uses P v a ∧ Uses P v b) ∨ (Uses P v a ∧ Uses P v c) ∨ (Uses P v b ∧ Uses P v c) := by
      rcases only x hx with rfl|rfl|rfl <;> rcases only y hy with rfl|rfl|rfl <;> tauto
    by_cases u : Uses P v a <;> by_cases w : Uses P v b <;> by_cases z : Uses P v c <;> simp_all

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.local_label_degree
