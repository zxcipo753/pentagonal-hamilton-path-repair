import FourWindowCycle
import Mathlib.Data.Finset.Sort

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

/-- The six sites on a 26-cycle in the extremal four-window packing. -/
def extremalSites : Finset (Fin 26) := {0,4,8,13,17,21}

private def offsets (d : Fin 5 → Fin 3) : Fin 6 → Fin 26 :=
  Fin.cases 0 (fun j=>((4*(j.val+1)+(d j).val:ℕ):Fin 26))

-- The five excesses over gaps of length four are cumulative.
-- Each is 0, 1 or 2, so this is a fixed table of numerical partitions.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gap_partition : ∀d : Fin 5 → Fin 3, Monotone d →
    (Finset.univ.filter (fun k=>(offsets d k).val%2=0)).card=3 →
    ∃i : Fin 6, ∀j : Fin 26,(∃k,offsets d k=offsets d i+j) ↔ j∈extremalSites := by
  decide +kernel

private theorem inside_gap {C : Finset (Fin 26)}
    (win : ∀t : Fin 26,(Finset.univ.filter (fun j : Fin 4=>t+(j.val:Fin 26)∈C)).card≤1)
    {x y : Fin 26} (hx : x∈C) (hy : y∈C) (neq : x≠y) {dist : ℕ} (small : dist<4)
    (eqv : x+(dist:Fin 26)=y) : False := by
  let D := Finset.univ.filter (fun j : Fin 4=>x+(j.val:Fin 26)∈C)
  have zero : (0:Fin 4)∈D := by simpa [D] using hx
  have other : (⟨dist,small⟩:Fin 4)∈D := by simpa [D,eqv] using hy
  have same := Finset.card_le_one.mp (win x) _ zero _ other
  have hz := congrArg Fin.val same
  change 0=dist at hz
  exact neq (by simpa [←hz] using eqv)

theorem alternating_offset (s : Fin 26 → Bool) (flip : ∀j,s (j+1)= !(s j)) (x j : Fin 26) :
    s (x+j)=s x ↔ j.val%2=0 := by
  have alt (n : ℕ) : s (x+(n:Fin 26)) = if n%2=0 then s x else !(s x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc,flip,ih]
      rcases Nat.mod_two_eq_zero_or_one n with a|a <;> cases s x <;> simp [a,Nat.add_mod]
  have h:=alt j.val
  rw [Fin.cast_val_eq_self] at h
  rw [h]
  cases s x <;> by_cases e : j.val%2=0 <;> simp [e]

/-- Six marked sites on a bipartite 26-cycle, three on each side, with
at most one mark in every four-site window, form two translated triples. -/
theorem packed_twenty_six_pattern (C : Finset (Fin 26)) (size : C.card=6)
    (win : ∀t : Fin 26,(Finset.univ.filter (fun j : Fin 4=>t+(j.val:Fin 26)∈C)).card≤1)
    (s : Fin 26 → Bool) (flip : ∀t,s (t+1)= !(s t))
    (half : ∀v,(C.filter (fun j=>s j=v)).card=3) :
    ∃t : Fin 26, ∀j : Fin 26,t+j∈C ↔ j∈extremalSites := by
  classical
  let o := C.orderEmbOfFin size
  have mem (i) : o i∈C := C.orderEmbOfFin_mem size i
  have rep (x) : x∈C ↔ ∃j,o j=x := by
    change x∈(C:Set (Fin 26)) ↔ _
    rw [←C.range_orderEmbOfFin size]; rfl
  have sep (i : Fin 5) : (o i.castSucc).val+4≤(o i.succ).val := by
    have lt : (o i.castSucc).val < (o i.succ).val := o.strictMono (Fin.castSucc_lt_succ i)
    apply Nat.le_of_not_lt
    intro close
    apply inside_gap win (mem i.castSucc) (mem i.succ) (fun eqv=>lt.ne (congrArg Fin.val eqv)) (dist:=(o i.succ).val-(o i.castSucc).val) (by omega)
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    have a := (o i.succ).isLt
    omega
  have wrap : (o 5).val+4≤(o 0).val+26 := by
    have lt : (o 0).val < (o 5).val := o.strictMono (by decide : (0:Fin 6)<5)
    apply Nat.le_of_not_lt
    intro close
    apply inside_gap win (mem 5) (mem 0) (fun eqv=>lt.ne (congrArg Fin.val eqv.symm)) (dist:=26+(o 0).val-(o 5).val) (by omega)
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    have a := (o 0).isLt
    have b := (o 5).isLt
    omega
  have h1 : (o 0).val+4≤(o 1).val := sep 0
  have h2 : (o 1).val+4≤(o 2).val := sep 1
  have h3 : (o 2).val+4≤(o 3).val := sep 2
  have h4 : (o 3).val+4≤(o 4).val := sep 3
  have h5 : (o 4).val+4≤(o 5).val := sep 4
  let d (j : Fin 5) : Fin 3 := ⟨(o j.succ).val - (o 0).val - 4*(j.val+1),by
    fin_cases j
    · change (o 1).val - (o 0).val - 4<3; omega
    · change (o 2).val - (o 0).val - 8<3; omega
    · change (o 3).val - (o 0).val - 12<3; omega
    · change (o 4).val - (o 0).val - 16<3; omega
    · change (o 5).val - (o 0).val - 20<3; omega⟩
  have mono : Monotone d := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    fin_cases j <;> change (d _).val≤(d _).val <;> simp [d] <;> omega
  have positions (j) : o j=o 0+offsets d j := by
    fin_cases j
    · simp [offsets]
    · apply Fin.ext
      change (o 1).val=((o 0).val+(4+((o 1).val-(o 0).val-4))%26)%26
      rw [Nat.add_mod_mod]
      have := (o 1).isLt
      omega
    · apply Fin.ext
      change (o 2).val=((o 0).val+(8+((o 2).val-(o 0).val-8))%26)%26
      rw [Nat.add_mod_mod]
      have := (o 2).isLt
      omega
    · apply Fin.ext
      change (o 3).val=((o 0).val+(12+((o 3).val-(o 0).val-12))%26)%26
      rw [Nat.add_mod_mod]
      have := (o 3).isLt
      omega
    · apply Fin.ext
      change (o 4).val=((o 0).val+(16+((o 4).val-(o 0).val-16))%26)%26
      rw [Nat.add_mod_mod]
      have := (o 4).isLt
      omega
    · apply Fin.ext
      change (o 5).val=((o 0).val+(20+((o 5).val-(o 0).val-20))%26)%26
      rw [Nat.add_mod_mod]
      have := (o 5).isLt
      omega
  have balance : (Finset.univ.filter (fun j=>(offsets d j).val%2=0)).card=3 := by
    let I := Finset.univ.filter (fun j=>(offsets d j).val%2=0)
    have image : I.image o=C.filter (fun t=>s t=s (o 0)) := by
      ext x
      constructor
      · intro hi
        obtain ⟨j,hm,rfl⟩ := Finset.mem_image.mp hi
        have colour := (alternating_offset s flip (o 0) (offsets d j)).mpr (Finset.mem_filter.mp hm).2
        rw [←positions] at colour
        exact Finset.mem_filter.mpr ⟨mem j,colour⟩
      · intro hx
        obtain ⟨m,c⟩ := Finset.mem_filter.mp hx
        obtain ⟨j,rfl⟩ := (rep x).mp m
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (alternating_offset s flip (o 0) (offsets d j)).mp ((positions j).symm ▸ c)⟩,rfl⟩
    change I.card=3
    rw [←Finset.card_image_of_injective I o.injective,image,half]
  obtain ⟨i,character⟩ := gap_partition d mono balance
  refine ⟨o i,fun j=>(rep _).trans ((?_ : (∃k,o k=o i+j) ↔ _).trans (character j))⟩
  constructor <;> rintro ⟨k,h⟩ <;> refine ⟨k,?_⟩
  · rw [positions k,positions i,add_assoc] at h
    exact add_left_cancel h
  · rw [positions k,positions i,add_assoc,h]

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.packed_twenty_six_pattern
