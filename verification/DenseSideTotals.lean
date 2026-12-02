import DenseElevenConditions
namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage
open scoped BigOperators Classical

private def need (e c : Nat) : Nat := if c=0 ∨ c=e then 4 else 3

/-- Count the used matching ports block by block on a specified side of the quotient. -/
noncomputable def sideTotal (r : Nat) (P : List Nat) (off : Nat) : Nat :=
  ∑b : Fin 11,∑c : Fin 5, if Used r P (5*(b.val+off)+c.val) then 1 else 0

private theorem each_colour {r e : Nat} {P : List Nat} (hits : Hits r e P) (c : Fin 5) :
    12-need e c.val ≤ ∑b : Fin 11, if Used r P (5*b.val+c.val) then 1 else 0 := by
  classical
  let A := (Finset.univ : Finset (Fin 11)).filter (fun i=>Used r P (5*i.val+c.val))
  let B := (Finset.univ : Finset (Fin 11)).filter (fun i=>¬Used r P (5*i.val+c.val))
  have card : A.card+B.card=11 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.filter_card_add_filter_neg_card_eq_card
      (s:=Finset.univ) (fun i : Fin 11=>Used r P (5*i.val+c.val))
  have sm : B.card < need e c.val := by
    by_contra! bad
    obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq bad
    let I := T.toList.map Fin.val
    have nd : I.Nodup := T.nodup_toList.map Fin.val_injective
    have small (i : Nat) (hi : i∈I) : i<11 := by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
      exact b.isLt
    have len : I.length=(if c.val=0 ∨ c.val=e then 4 else 3) := by simpa only [I,List.length_map,Finset.length_toList] using size
    obtain ⟨i,hi,active⟩ := hits c.val c.isLt I nd small len
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact (Finset.mem_filter.mp (sub (Finset.mem_toList.mp hb))).2 active
  change 12-need e c.val ≤ ∑b : Fin 11, if Used r P (5*b.val+c.val) then (1:Nat) else 0
  rw [Finset.sum_boole]
  change 12-need e c.val ≤ A.card
  omega

/-- The end colours contribute at least eight matches each and every other
colour at least nine. Counts agree on the two sides of each matching. -/
theorem left_total_ge {r e : Nat} {P : List Nat} (hits : Hits r e P) (he : e<5) :
    (if e=0 then 44 else 43 : Nat) ≤ sideTotal r P 0 := by
  classical
  have floors (c : Fin 5) : (if c.val=0 ∨ c.val=e then 8 else 9 : Nat) ≤
      ∑b : Fin 11,if Used r P (5*b.val+c.val) then 1 else 0 := by
    have cc := each_colour hits c
    change (if c.val=0 ∨ c.val=e then 8 else 9 : Nat) ≤ _
    by_cases eqv : c.val=0 ∨ c.val=e
    · simpa only [need,if_pos eqv] using cc
    · simpa only [need,if_neg eqv] using cc
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>floors c)
  have total : (∑c : Fin 5,if c.val=0 ∨ c.val=e then (8:Nat) else 9) = (if e=0 then 44 else 43) :=
    (show ∀i : Fin 5,(∑c : Fin 5,if c.val=0 ∨ c.val=i.val then (8:Nat) else 9) =
      (if i.val=0 then 44 else 43) from by decide +kernel) ⟨e,he⟩
  rw [total] at bound
  simpa only [sideTotal,Nat.add_zero,Finset.sum_comm (s:=@Finset.univ (Fin 11) _) (t:=@Finset.univ (Fin 5) _)] using bound

private def shift (s : Nat) (c : Fin 5) : Fin 11 ≃ Fin 11 :=
  Equiv.addRight ((s^c.val : Nat) : Fin 11)

private theorem mates (r : Nat) (hr : r<11) (c : Fin 5) (b : Fin 11) :
    step r (5*b.val+c.val) 2=5*((shift r c b).val+11)+c.val ∧
    step r (5*((shift r c b).val+11)+c.val) 2=5*b.val+c.val :=
  (show ∀(s : Fin 11)(i : Fin 5)(j : Fin 11),
      step s.val (5*j.val+i.val) 2=5*((shift s.val i j).val+11)+i.val ∧
      step s.val (5*((shift s.val i j).val+11)+i.val) 2=5*j.val+i.val from by decide +kernel) ⟨r,hr⟩ c b

theorem side_total_eq {r : Nat} (hr : r<11) (P : List Nat) : sideTotal r P 0=sideTotal r P 11 := by
  classical
  unfold sideTotal
  simp only [Nat.add_zero]
  rw [Finset.sum_comm (s:=@Finset.univ (Fin 11) _) (t:=@Finset.univ (Fin 5) _)]
  rw [Finset.sum_comm (s:=@Finset.univ (Fin 11) _) (t:=@Finset.univ (Fin 5) _)]
  apply Finset.sum_congr rfl
  intro c _
  let f := fun b : Fin 11=>if Used r P (5*(b.val+11)+c.val) then 1 else (0:Nat)
  rw [←(shift r c).sum_comp f]
  apply Finset.sum_congr rfl
  intro b _
  have pair := mates r hr c b
  have hit : Used r P (5*b.val+c.val) ↔ Used r P (5*((shift r c b).val+11)+c.val) := by
    simp only [Used,pair.1,pair.2,or_comm]
  simp only [f,hit]

theorem total_used_ge {r e : Nat} {P : List Nat} (hr : r<11) (he : e<5) (hits : Hits r e P)
    (offset : Nat) (side : offset=0 ∨ offset=11) :
    (if e=0 then 44 else 43 : Nat) ≤ sideTotal r P offset := by
  rcases side with rfl|rfl
  · exact left_total_ge hits he
  · rw [←side_total_eq hr]
    exact left_total_ge hits he

end CubicTrap.HaarPentagon.DenseEleven
