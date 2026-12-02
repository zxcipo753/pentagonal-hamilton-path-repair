import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

private theorem four_window_gap {N : ℕ} [NeZero N] (C : Finset (Fin N)) (count : C.card=6)
    (win : ∀t : Fin N,(Finset.univ.filter (fun j : Fin 4=>t+(j.val:Fin N)∈C)).card≤1) :
    24≤N ∧ (N=24 → ∀t : Fin N, t∈C → t+4∈C) := by
  classical
  let mark (t : Fin N) : ℕ := if t∈C then 1 else 0
  let tally (t : Fin N) := ∑j : Fin 4, mark (t+(j.val:Fin N))
  have htotal : ∑ t, mark t = 6 := by simpa [mark] using count
  have shifted (j : Fin 4) : ∑t : Fin N,mark (t+(j.val:Fin N))=6 :=
    (Equiv.sum_comp (Equiv.addRight (j.val : Fin N)) mark).trans htotal
  have total : ∑ t, tally t=24 := by
    simp only [tally]
    rw [Finset.sum_comm]
    simp_rw [shifted]
    decide
  have bound (t : Fin N) : tally t≤1 := by simpa [tally,mark] using win t
  have ub := Finset.sum_le_sum (s:=Finset.univ) (fun t _=>bound t)
  simp [total] at ub
  refine ⟨ub,?_⟩
  intro eqn t member
  have saturated (k : Fin N) : tally k=1 := by
    apply (Finset.sum_eq_sum_iff_of_le (fun x _=>bound x)).mp _ k (Finset.mem_univ _)
    simp [total,eqn]
  have telescope (k : Fin N) : tally k+mark (k+4)=mark k+tally (k+1) := by
    simp only [tally,Fin.sum_univ_four,Fin.isValue,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,add_zero]
    have one : (1 : Fin 4).val=1 := rfl
    have two : (2 : Fin 4).val=2 := rfl
    have three : (3 : Fin 4).val=3 := rfl
    simp only [one,two,three,Nat.cast_one,Nat.cast_ofNat]
    ring_nf
  have same := telescope t
  rw [saturated,saturated] at same
  have h := (show mark t=mark (t+4) by omega)
  by_contra no
  simp [mark,member,no] at h

private theorem add_two_shore {N : ℕ} [NeZero N] (s : Fin N → Bool)
    (switch : ∀t,s (t+1)= !(s t)) (t : Fin N) : s (t+2)=s t := by
  rw [show t+2=(t+1)+1 by ring,switch,switch,Bool.not_not]

private theorem exclude_twenty_four (C : Finset (Fin 24)) (count : C.card=6)
    (period : ∀t,t∈C → t+4∈C) (s : Fin 24 → Bool) (switch : ∀t,s (t+1)= !(s t))
    (v w : Fin 24) (hv : v∈C) (hw : w∈C) (different : s v≠s w) : False := by
  classical
  let orb (j : Fin 6) := v+((4*j.val:ℕ):Fin 24)
  have oi : Function.Injective orb := by
    intro j k h
    have ax := congrArg Fin.val (add_left_cancel h : ((4*j.val:ℕ):Fin 24)=((4*k.val:ℕ):Fin 24))
    simp only [Fin.val_natCast] at ax
    rw [Nat.mod_eq_of_lt (by have := j.isLt; omega),Nat.mod_eq_of_lt (by have := k.isLt; omega)] at ax
    exact Fin.ext (by omega)
  have four (t : Fin 24) : s (t+4)=s t := by
    rw [show t+4=t+2+2 by ring,add_two_shore s switch,add_two_shore s switch]
  have orbit (n : ℕ) : v+((4*n:ℕ):Fin 24)∈C ∧ s (v+((4*n:ℕ):Fin 24))=s v := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have step : v+((4*(n+1):ℕ):Fin 24)=v+((4*n:ℕ):Fin 24)+4 := by push_cast; ring
      rw [step,four]
      exact ⟨period _ ih.1,ih.2⟩
  have eqC : Finset.univ.image orb=C := Finset.eq_of_subset_of_card_le (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (orbit j.val).1) (by simp [Finset.card_image_of_injective _ oi,count])
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (eqC.symm ▸ hw)
  exact different (orbit j.val).2.symm

private theorem exclude_twenty_five (s : Fin 25 → Bool) (switch : ∀t,s (t+1)= !(s t)) : False := by
  have A (j : ℕ) : s ((2*j:ℕ):Fin 25)=s 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((2*(j+1):ℕ):Fin 25)=((2*j:ℕ):Fin 25)+2 by push_cast;ring,add_two_shore s switch,ih]
  have eqv : s 1=s 0 := A 13
  have opp : s 1= !(s 0) := by simpa using switch 0
  rw [eqv] at opp
  exact (show ∀b : Bool,b≠ !b by decide) _ opp

/-- A two-coloured circuit through all six ring vertices has length at least
twenty-six if every four consecutive vertices contain at most one mark. -/
theorem four_window_cycle_size {ι : Type} (G : SimpleGraph ι) (b : Fin 6 → ι) (binj : Function.Injective b) (ring : ∀j,G.Adj (b j) (b (j+1)))
    {N : ℕ} [NeZero N] (size : 4≤N) (v : Fin N → ι) (vinj : Function.Injective v)
    (along : ∀t,G.Adj (v t) (v (t+1)))
    (off : ∀t i j,v t=b i → v (t+1)=b j → False) (visits : ∀i,∃t,v t=b i)
    (shore : ι → Bool) (flip : ∀{x y},G.Adj x y → shore y= !(shore x))
    (small : ∀w : Fin 4 → ι, Function.Injective w →
      (∀j : Fin 3,G.Adj (w j.castSucc) (w j.succ)) →
      (∀j : Fin 3,∀i k,w j.castSucc=b i → w j.succ=b k → False) →
      (Finset.univ.filter (fun j=>w j∈Set.range b)).card≤1) :
    26≤N := by
  classical
  choose loc atLoc using visits
  let C := Finset.univ.image loc
  have li : Function.Injective loc := fun i j eqv=>binj ((atLoc i).symm.trans ((congrArg v eqv).trans (atLoc j)))
  have card : C.card=6 := by simp [C,Finset.card_image_of_injective _ li]
  have iff (t : Fin N) : t∈C ↔ v t∈Set.range b := by
    constructor
    · rintro mem
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
      exact ⟨i,(atLoc i).symm⟩
    · rintro ⟨i,eqv⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,vinj ((atLoc i).trans eqv)⟩
  have window (t : Fin N) : (Finset.univ.filter (fun j : Fin 4=>t+(j.val:Fin N)∈C)).card≤1 := by

    let w := fun j : Fin 4=>v (t+(j.val:Fin N))
    have wi : Function.Injective w := by
      intro i j eqv
      have h := congrArg Fin.val (add_left_cancel (vinj eqv) : (i.val:Fin N)=(j.val:Fin N))
      apply Fin.ext
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le size),Nat.mod_eq_of_lt (j.isLt.trans_le size)] using h
    have step (j : Fin 3) : t+(j.succ.val:Fin N)=(t+(j.castSucc.val:Fin N))+1 := by
      change t+((j.val+1:ℕ):Fin N)=_
      rw [Nat.cast_add,Nat.cast_one,add_assoc]
      rfl
    have bound := small w wi
      (fun j=>by simpa only [w,step] using along (t+(j.castSucc.val:Fin N)))
      (fun j i k x y=>off _ i k x (by simpa only [w,step] using y))
    simpa only [iff,w] using bound
  obtain ⟨low,period⟩ := four_window_gap C card window
  have colours (t : Fin N) : shore (v (t+1))= !(shore (v t)) := flip (along t)
  have opposite : shore (v (loc 0))≠shore (v (loc 1)) := by
    have shift : shore (b 1)= !(shore (b 0)) := flip (ring 0)
    rw [atLoc,atLoc,shift]
    exact (show ∀s : Bool,s≠ !s by decide) _
  have hvC (j : Fin 6) : loc j∈C := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  apply Nat.le_of_not_gt
  intro less
  have cases : N=24 ∨ N=25 := by omega
  rcases cases with rfl|rfl
  · exact exclude_twenty_four C card (period rfl) (fun t=>shore (v t)) colours (loc 0) (loc 1) (hvC 0) (hvC 1) opposite
  · exact exclude_twenty_five (fun t=>shore (v t)) colours

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.four_window_cycle_size
