import DenseElevenConditions
namespace CubicTrap.HaarPentagon.DenseEleven

private def leftCap (i : Fin 11) : Nat := if i=0 then 3 else 4
private def rightCap (h t i : Fin 11) : Nat :=
  if i=h then (if i=t then 3 else 2) else (if i=t then 5 else 4)
private def evenCap (h i : Fin 11) : Nat := if i=h then 2 else 4

private theorem left_sum : ∑i : Fin 11,leftCap i = 43 := by decide +kernel
private theorem even_sum : ∀h : Fin 11,(∑i : Fin 11,evenCap h i)=42 := by decide +kernel
private theorem right_sum : ∀h t : Fin 11,(∑i : Fin 11,rightCap h t i)=43 := by decide +kernel

private theorem pointwise {m cap : Fin 11→Nat} (le : ∀i,m i≤cap i)
    (full : (∑i,cap i) ≤ ∑i,m i) (i : Fin 11) : m i=cap i := by
  by_contra neq
  have low:=Finset.sum_lt_sum (s:=Finset.univ) (fun j _=>le j)
    ⟨i,Finset.mem_univ i,lt_of_le_of_ne (le i) neq⟩
  omega

/-- Equality in the two side degree bounds determines every block degree.
Here the shield has physical block number h+11 and k is the final block. -/
theorem sharp_block_degrees (m : Nat→Nat) (h : Fin 11) (k : Fin 22) (e : Nat)
    (five : ∀b : Fin 22,m b.val≤5) (zero : m 0≤3) (shield : m (h.val+11)≤3)
    (parity : ∀b : Fin 22,(m b.val+(if 0=b.val then 1 else 0)+(if k.val=b.val then 1 else 0))%2=0)
    (ml : (if e=0 then 44 else 43 : Nat)≤∑i : Fin 11,m i.val)
    (mr : (if e=0 then 44 else 43 : Nat)≤∑i : Fin 11,m (i.val+11)) :
    11≤k.val ∧ e≠0 ∧ (∑i : Fin 11,m i.val)=43 ∧ (∑i : Fin 11,m (i.val+11))=43 ∧
    (∀i : Fin 11,m i.val=(if i=0 then 3 else 4)) ∧
    (∀i : Fin 11,m (i.val+11)=
      if i=h then (if k.val=i.val+11 then 3 else 2) else (if k.val=i.val+11 then 5 else 4)) := by
  have right (i : Fin 11) : i.val+11<22 := by omega
  have side : 11≤k.val := by
    by_contra kb
    have every (i : Fin 11) : m (i.val+11)≤evenCap h i := by
      have p:=parity ⟨i.val+11,right i⟩
      have f:=five ⟨i.val+11,right i⟩
      change (m (i.val+11)+(if 0=i.val+11 then 1 else 0)+(if k.val=i.val+11 then 1 else 0))%2=0 at p
      change m (i.val+11)≤5 at f
      simp only [show ¬0=i.val+11 by omega,show ¬k.val=i.val+11 by omega,if_false,add_zero] at p
      by_cases eqv : i=h
      · subst i; simp [evenCap]; omega
      · simp [evenCap,eqv]; omega
    have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>every j)
    rw [even_sum] at bound
    split at mr <;> omega
  have left (i : Fin 11) : m i.val≤leftCap i := by
    have p:=parity ⟨i.val,by omega⟩
    have f:=five ⟨i.val,by omega⟩
    change (m i.val+(if 0=i.val then 1 else 0)+(if k.val=i.val then 1 else 0))%2=0 at p
    change m i.val≤5 at f
    by_cases iz : i=0
    · subst i; exact zero
    · have nz : 0≠i.val := by intro q; exact iz (Fin.ext q.symm)
      simp only [nz,show k.val≠i.val by omega,if_false,add_zero] at p
      simp [leftCap,iz]; omega
  have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>left j)
  rw [left_sum] at bound
  have e0 : e≠0 := by intro eqv; rw [if_pos eqv] at ml; omega
  rw [if_neg e0] at ml mr
  let t : Fin 11 := ⟨k.val-11,by omega⟩
  have char (i : Fin 11) : k.val=i.val+11 ↔ i=t := by
    constructor
    · intro same; apply Fin.ext; change i.val=k.val-11; omega
    · rintro rfl; change k.val=k.val-11+11; omega
  have allR (i : Fin 11) : m (i.val+11)≤rightCap h t i := by
    have p:=parity ⟨i.val+11,right i⟩
    have f:=five ⟨i.val+11,right i⟩
    change m (i.val+11)≤5 at f
    change (m (i.val+11)+(if 0=i.val+11 then 1 else 0)+(if k.val=i.val+11 then 1 else 0))%2=0 at p
    simp only [show ¬0=i.val+11 by omega,if_false,add_zero,char] at p
    by_cases ih : i=h
    · subst i
      by_cases ht : h=t
      · simpa only [rightCap,if_pos rfl,if_pos ht] using shield
      · simp [rightCap,ht]
        simp only [if_neg ht,add_zero] at p
        omega
    · by_cases it : i=t
      · simpa only [rightCap,if_neg ih,if_pos it] using f
      · simp only [rightCap,if_neg ih,if_neg it]
        simp only [if_neg it,add_zero] at p
        omega
  have boundR:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>allR j)
  rw [right_sum] at boundR
  refine ⟨side,e0,by omega,by omega,fun i=>pointwise left (left_sum.symm ▸ ml) i,?_⟩
  intro i
  simpa only [rightCap,char] using pointwise allR ((right_sum h t).symm ▸ mr) i

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.sharp_block_degrees
