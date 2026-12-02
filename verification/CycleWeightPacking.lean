import AdverseWeightGeneral
import MaximumPortPacking

namespace CubicTrap.PentagonFactor.ShieldPort
open scoped BigOperators

/-- If every sparse block can be counted against a different ordinary block
of weight at least three, the rank budget pays two units per attained block. -/
theorem cycle_weight_packing {V : Type} [Finite V] (S : Set V) (thin : V → Prop)
    (F : V) (W : V → ℕ) (k : ℕ) (inF : F∈S) (nonthin : ¬thin F)
    (cap : ∀C : Finset V,(∑ v ∈ C,W v)≤2*k+1) (shield : 1≤W F)
    (one : ∀v∈S,v≠F → 1≤W v) (two : ∀v∈S,v≠F → ¬thin v → 2≤W v)
    (count : (S ∩ {v | thin v}).ncard ≤ (S ∩ {v | v≠F ∧ 3≤W v}).ncard) :
    S.ncard≤k+1 := by
  classical
  letI := Fintype.ofFinite V
  let T := S.toFinset
  let C := T.filter thin
  let B := T.filter (fun v => ¬thin v)
  let D := T.filter (fun v => v≠F ∧ 3≤W v)
  have sz : S.ncard=T.card := Set.ncard_eq_toFinset_card' _
  have sc : (S ∩ {v | thin v}).ncard=C.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [C,T]
  have sd : (S ∩ {v | v≠F ∧ 3≤W v}).ncard=D.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [D,T]
  have split : C.card+B.card=T.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have sumB : (∑ v ∈ T, if v∈B then 1 else 0 : ℕ)=B.card := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.filter_subset ..)]; simp [B]
  have sumD : (∑ v ∈ T, if v∈D then 1 else 0 : ℕ)=D.card := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.filter_subset ..)]; simp [D]
  have fT : F∈T := Set.mem_toFinset.mpr inF
  have unit : (∑ v ∈ T, if v=F then 1 else 0 : ℕ)=1 := by simp [fT]
  have point (v : V) (ht : v∈T) :
      1+(if v∈B then 1 else 0)+(if v∈D then 1 else 0) ≤ W v + (if v=F then 1 else 0) := by
    have hs : v∈S := Set.mem_toFinset.mp ht
    by_cases atF : v=F
    · subst v; simp [B,D,ht,nonthin]; omega
    · have pos := one v hs atF
      by_cases sp : thin v
      · by_cases hi : 3≤W v <;> simp [B,D,ht,atF,sp,hi] <;> omega
      · have heavy := two v hs atF sp
        by_cases hi : 3≤W v <;> simp [B,D,ht,atF,sp,hi]
        omega
  have total := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,sumB,sumD,unit] at total
  have budget := cap T
  omega
end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.cycle_weight_packing
