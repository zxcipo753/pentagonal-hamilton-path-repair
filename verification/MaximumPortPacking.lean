import FiveUnitPacking
import TricyclicRoutesMaximum

namespace CubicTrap.PentagonFactor.ShieldPort
open scoped BigOperators

/-- The extra unit at a matching maximum improves the joint lower bound
on the attained vertices and those which are not sparse. -/
theorem attained_weight_packing {V : Type} [Finite V] (S : Set V) (thin : V → Prop)
    (a : V) (W : V → ℕ) (M : ℕ)
    (budget : ∀ C : Finset V, (∑ v ∈ C, W v) ≤ M)
    (one : ∀ v ∈ S, v ≠ a → 1 ≤ W v)
    (two : ∀ v ∈ S, v ≠ a → ¬thin v → 2 ≤ W v)
    (top : ∃ t ∈ S, (t = a → 1 ≤ W t) ∧ (t ≠ a → 3 ≤ W t)) :
    S.ncard + (S \ {v | thin v}).ncard ≤ M + 1 ∧
      (a ∉ S → S.ncard + (S \ {v | thin v}).ncard + 1 ≤ M) := by
  classical
  letI := Fintype.ofFinite V
  let T := S.toFinset
  let B := T.filter (fun v => ¬thin v)
  obtain ⟨t, ht, wt⟩ := top
  have tT : t ∈ T := Set.mem_toFinset.mpr ht
  have sT : S.ncard = T.card := Set.ncard_eq_toFinset_card' _
  have sB : (S \ {v | thin v}).ncard = B.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [B,T]
  let demand (v : V) := 1 + (if v ∈ B then 1 else 0 : ℕ)
  have incl : B ⊆ T := Finset.filter_subset ..
  have sumB : (∑ v ∈ T, if v ∈ B then 1 else 0 : ℕ) = B.card := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr incl]; simp
  have sumD : ∑ v ∈ T, demand v = T.card+B.card := by simp [demand,Finset.sum_add_distrib,sumB]
  have lower (v) (hv : v ∈ T) : demand v + (if v=t then 1 else 0 : ℕ) ≤
      W v + (if v=a then 2 else 0 : ℕ) := by
    have vs := Set.mem_toFinset.mp hv
    have d2 : demand v ≤ 2 := by simp only [demand]; split <;> decide
    by_cases va : v = a
    · by_cases vt : v = t
      · have w : 1 ≤ W v := vt.symm ▸ wt.1 (vt.symm.trans va)
        simp only [if_pos va,if_pos vt]; omega
      · simp only [if_pos va,if_neg vt]; omega
    · have dW : demand v ≤ W v := by
        by_cases vb : v ∈ B
        · simpa [demand,vb] using two v vs va (Finset.mem_filter.mp vb).2
        · simpa [demand,vb] using one v vs va
      by_cases vt : v = t
      · have w : 3 ≤ W v := vt.symm ▸ wt.2 (fun a => va (vt.trans a))
        simp only [if_neg va,if_pos vt]; omega
      · simpa [va,vt] using dW
  have tot := Finset.sum_le_sum lower
  have marker : (∑ v ∈ T, if v=t then 1 else 0 : ℕ)=1 := by simp [tT]
  have allow : (∑ v ∈ T, if v=a then 2 else 0 : ℕ) ≤ 2 := by
    by_cases h : a∈T <;> simp [h]
  simp only [Finset.sum_add_distrib,sumD,marker] at tot
  rw [sT,sB]
  have cap := budget T
  refine ⟨by omega,?_⟩
  intro absent
  have ha : a ∉ T := by simpa [T] using absent
  have zero : (∑ v ∈ T, if v=a then 2 else 0 : ℕ) = 0 := by simp [ha]
  omega

/-- The attained set contains at least three nonsparse blocks whenever it
has at least four vertices and sparse blocks inject into pairs of the others. -/
theorem nonsparse_card_lower {V : Type} [Finite V] (S : Set V) (thin : V → Prop)
    (size : 4 ≤ S.ncard)
    (packing : (S ∩ {v | thin v}).ncard ≤ (S \ {v | thin v}).ncard.choose 2) :
    3 ≤ (S \ {v | thin v}).ncard := by
  classical
  letI := Fintype.ofFinite V
  let T := S.toFinset
  let B := T.filter (fun v => ¬thin v)
  let C := T.filter thin
  have sizeT : S.ncard=T.card := Set.ncard_eq_toFinset_card' _
  have sizeB : (S \ {v | thin v}).ncard=B.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [B,T]
  have sizeC : (S ∩ {v | thin v}).ncard=C.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [C,T]
  have total : C.card+B.card=T.card := Finset.filter_card_add_filter_neg_card_eq_card (s:=T) thin
  by_contra! small
  have h := (Nat.choose_le_choose 2 (show (S \ {v | thin v}).ncard ≤ 2 by omega)).trans
    (show Nat.choose 2 2 ≤ 1 by decide)
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.attained_weight_packing
