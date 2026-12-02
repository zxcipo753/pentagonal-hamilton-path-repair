import DenseBlockBounds
import DenseBlockDegrees
import DenseSideTotals

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage
open scoped Classical

private noncomputable def signature (r : Nat) (P : List Nat) (b : Nat) (i : Fin 5) :=
  decide (Used r P (5*b+i.val))

private def ones (f : Fin 5→Bool) : Nat := ∑i : Fin 5,if f i then 1 else 0

private theorem equals_degree (r : Nat) (P : List Nat) (b : Nat) :
    ones (signature r P b)=blockDegree r P b := by
  classical
  simp [ones,signature,blockDegree]

private theorem finite_masks : ∀ f : Fin 5→Bool,
    ones f≤5 ∧ (ones f=4 → ∃c,f c=false) ∧
    (4≤ones f → ∀i j,i≠j → f i=true ∨ f j=true) ∧
    (ones f=3 → f 2=false → f 3=false → f 0=true ∧ f 1=true ∧ f 4=true) := by
  decide +kernel

/-- The near-maximal column totals force exact row degrees and the final
endpoint lies on the right with nonzero colour. -/
theorem exact_side_degrees {r hh miss d : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (hk : hh=0 ∨ hh=4) (h : Physical r hh miss P) (last : P.getLast?=some d)
    (hits : Hits r (d%5) P) :
    55≤d ∧ d%5≠0 ∧ sideTotal r P 0=43 ∧ sideTotal r P 11=43 ∧
    (∀i : Fin 11, blockDegree r P i.val=if i=0 then 3 else 4) ∧
    (∀i : Fin 11, blockDegree r P (i.val+11)=
       if i.val+11=step r 2 2/5 then (if d/5=i.val+11 then 3 else 2)
       else if d/5=i.val+11 then 5 else 4) := by
  have rb : r<11 := by simp at hr; omega
  have bounds := (h.span d |>.mp (List.mem_of_getLast? last)).1
  have shield_side : 11≤step r 2 2/5 ∧ step r 2 2/5<22 :=
    (show ∀ s : Fin 11, 11≤step s.val 2 2/5 ∧ step s.val 2 2/5<22 by decide +kernel) ⟨r,rb⟩
  let B : Fin 11 := ⟨step r 2 2/5-11,by omega⟩
  have Bval : B.val+11=step r 2 2/5 := by change step r 2 2/5-11+11=_; omega
  let k : Fin 22:=⟨d/5,by omega⟩
  have caps:=special_caps hr hk h
  have upper (i : Fin 22) : blockDegree r P i.val≤5 :=
    equals_degree r P i.val ▸ (finite_masks (signature r P i.val)).1
  have raw0:=total_used_ge rb (Nat.mod_lt _ (by decide : 0<5)) hits 0 (.inl rfl)
  have raw11:=total_used_ge rb (Nat.mod_lt _ (by decide : 0<5)) hits 11 (.inr rfl)
  have side0 : sideTotal r P 0=∑i : Fin 11,blockDegree r P i.val := by simp [sideTotal,blockDegree]
  have side11 : sideTotal r P 11=∑i : Fin 11,blockDegree r P (i.val+11) := rfl
  have args:=sharp_block_degrees (blockDegree r P) B k (d%5) upper caps.2.1
    (Bval.symm ▸ caps.2.2) (degree_parity hr h last) (side0 ▸ raw0) (side11 ▸ raw11)
  obtain ⟨side,col,left,right,lp,rp⟩:=args
  refine ⟨by change 11≤d/5 at side; omega,col,side0.trans left,side11.trans right,lp,?_⟩
  intro i
  have test : i.val+11=step r 2 2/5 ↔ i=B := by rw [←Bval,Nat.add_right_cancel_iff,Fin.ext_iff]
  simpa only [test] using rp i

set_option maxHeartbeats 800000 in
/-- The row conditions used by the port certificate follow from the
unrestricted physical path and the per-colour lower bounds. -/
theorem dense_saturation {r hh miss d : Nat} {P : List Nat} (hr : r∈[3,4,5,9])
    (hk : hh=0 ∨ hh=4) (h : Physical r hh miss P) (last : P.getLast?=some d)
    (hits : Hits r (d%5) P) :
    Saturated r P ∧ 55≤d ∧ ∀ b,0<b → b<11 → ∃c,c<5 ∧ ¬Used r P (5*b+c) := by
  classical
  obtain ⟨side,_,_,_,left,right⟩:=exact_side_degrees hr hk h last hits
  obtain ⟨⟨no2,no3⟩,_,_⟩:=special_caps hr hk h
  have upper:=finite_masks (signature r P 0)
  have d0 : ones (signature r P 0)=3 :=
    (equals_degree r P 0).trans (by simpa using left 0)
  have a2 : signature r P 0 2=false := by simpa [signature] using no2
  have a3 : signature r P 0 3=false := by simpa [signature] using no3
  have zz:=upper.2.2.2 d0 a2 a3
  have z : Used r P 0 ∧ Used r P 1 ∧ Used r P 4 := by simpa [signature] using zz
  have nonzero {b : Nat} (ne : b≠0) (bound : b<11) : blockDegree r P b=4 := by
    let i : Fin 11:=⟨b,bound⟩
    have ni : i≠0 := fun h=>ne (congrArg Fin.val h)
    simpa only [if_neg ni] using left i
  refine ⟨⟨?_,?_⟩,side,?_⟩
  · intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact z.1
    · exact z.2.1
    · exact z.2.2
  · intro b bb nz off i j bi bj diff
    have n : 4≤ones (signature r P b) := by
      rw [equals_degree]
      by_cases isL : b<11
      · exact le_of_eq (nonzero nz isL).symm
      · let k : Fin 11:=⟨b-11,by omega⟩
        have ky : k.val+11=b := by change b-11+11=b; omega
        have dec:=right k
        rw [ky,if_neg off] at dec
        split at dec <;> omega
    have pair:=(finite_masks (signature r P b)).2.2.1 n ⟨i,bi⟩ ⟨j,bj⟩ (fun eqv=>diff (congrArg Fin.val eqv))
    simpa [signature] using pair
  · intro b pos bb
    have four:=(equals_degree r P b).trans (nonzero (by omega) bb)
    obtain ⟨c,nouse⟩:=(finite_masks (signature r P b)).2.1 four
    exact ⟨c.val,c.isLt,by simpa [signature] using nouse⟩

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.exact_side_degrees
#print axioms CubicTrap.HaarPentagon.DenseEleven.dense_saturation
