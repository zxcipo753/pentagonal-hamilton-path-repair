import HaarSparsePacking
import RankTwoCore

namespace CubicTrap.PentagonFactor.ShieldPort
open scoped BigOperators

/-- A budget of five units, together with injective assignment of sparse
vertices to pairs of other vertices, leaves precisely four vertices and
exhausts the budget away from the distinguished vertex. -/
theorem five_unit_packing {V : Type} [Finite V] (S : Set V) (thin : V → Prop)
    (a : V) (W : V → ℕ) (large : 4≤S.ncard)
    (budget : ∀C : Finset V, (∑v∈C,W v)≤5)
    (one : ∀v∈S,v≠a → 1≤W v)
    (two : ∀v∈S,v≠a → ¬thin v → 2≤W v)
    (pack : (S ∩ {v | thin v}).ncard≤(S \ {v | thin v}).ncard.choose 2) :
    S.ncard=4 ∧ a∈S ∧ W a=0 := by
  classical
  letI := Fintype.ofFinite V
  let T := S.toFinset
  let B := T.filter (fun v=>¬thin v)
  let C := T.filter thin
  have sizeT : S.ncard=T.card := Set.ncard_eq_toFinset_card' _
  have sizeB : (S \ {v | thin v}).ncard=B.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [B,T]
  have sizeC : (S ∩ {v | thin v}).ncard=C.card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp [C,T]
  rw [sizeB,sizeC] at pack
  rw [sizeT] at large ⊢
  have total : C.card+B.card=T.card := Finset.filter_card_add_filter_neg_card_eq_card (s:=T) thin
  have heavy : 3≤B.card := by
    by_cases small : B.card≤2
    · have cap : B.card.choose 2≤1 := (Nat.choose_le_choose 2 small).trans (by decide)
      have capC := pack.trans cap
      omega
    · omega
  let demand (v : V) := 1+(if v∈B then 1 else 0 : ℕ)
  have incl : B⊆T := Finset.filter_subset ..
  have sumB : (∑v∈T,if v∈B then 1 else 0 : ℕ)=B.card := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr incl]; simp
  have sumD : ∑v∈T,demand v=T.card+B.card := by simp [demand,Finset.sum_add_distrib,sumB]
  have low (v) (inT : v∈T) (ne : v≠a) : demand v≤W v := by
    have sv : v∈S := Set.mem_toFinset.mp inT
    by_cases vb : v∈B
    · simpa [demand,vb] using two v sv ne (Finset.mem_filter.mp vb).2
    · simpa [demand,vb] using one v sv ne
  have aT : a∈T := by
    by_cases yes : a∈T
    · exact yes
    have lb := Finset.sum_le_sum (s:=T) (fun v hv=>low v hv (fun he=>yes (he ▸ hv)))
    have ub := budget T
    rw [sumD] at lb
    omega
  have lb := Finset.sum_le_sum (s:=T.erase a) (fun v hv=>low v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
  have d := Finset.sum_erase_add _ demand aT
  have w := Finset.sum_erase_add _ W aT
  have lim : demand a≤2 := by simp [demand]; split <;> decide
  have ub := budget T
  rw [sumD] at d
  exact ⟨by omega,Set.mem_toFinset.mp aT,by omega⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.five_unit_packing
