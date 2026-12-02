import ExtremalHexagonVisits

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

def visitOffset : Fin 6 → Fin 26 := ![0,4,8,13,17,21]

def visitSite (t : Fin 26) (j : Fin 6) : Fin 26 := t+visitOffset j

def afterShield (h : Fin 6) (k : Fin 5) : Fin 6 := h+1+k.castSucc

/-- If the shield is the last physical block of the closed spine, reading
the five other marked sites from its successor is the original linear order. -/
theorem chronological_after_shield (t : Fin 26) (h : Fin 6) (last : visitSite t h=25) :
    StrictMono (fun k : Fin 5=>visitSite t (afterShield h k)) := by
  revert last h t
  decide

private theorem site_injective (t : Fin 26) : Function.Injective (visitSite t) :=
  fun _ _ eqv=>(by decide : Function.Injective visitOffset) (add_left_cancel eqv)

private theorem half_shift (j : Fin 26) : 13+j∈extremalSites ↔ j∈extremalSites := by
  revert j; decide

private theorem first_three (j : Fin 6) : (visitOffset j).val%2=0 ↔ j.val<3 := by
  revert j; decide

/-- Number the marked sites so that the first three are on the shield
shore. Their chronology comes from the original oriented 26-cycle. -/
theorem oriented_visit_labels {ι : Type} (G : SimpleGraph ι) (b : Fin 6 → ι)
    (ring : ∀j,G.Adj (b j) (b (j+1)))
    (v : Fin 26 → ι) (vinj : Function.Injective v) (along : ∀j,G.Adj (v j) (v (j+1)))
    (shore : ι → Bool) (flip : ∀{x y},G.Adj x y → shore y= !(shore x))
    (phases : ∃t : Fin 26,∀j : Fin 26,v (t+j)∈Set.range b ↔ j∈extremalSites) :
    ∃t : Fin 26, ∃w : Fin 6 ≃ Fin 6, (∀j,v (visitSite t j)=b (w j)) ∧
      (∀j,(w j).val%2=0 ↔ j.val<3) ∧ (∀j,v (t+j)∈Set.range b ↔ j∈extremalSites) := by
  classical
  obtain ⟨p,hp⟩ := phases
  have alt (u : Fin 26) := flip (along u)
  have ready : ∃t : Fin 26, shore (v t)=shore (b 0) ∧
      ∀j : Fin 26,v (t+j)∈Set.range b ↔ j∈extremalSites := by
    by_cases same : shore (v p)=shore (b 0)
    · exact ⟨p,same,hp⟩
    · refine ⟨p+13,?_,fun j=>by rw [add_assoc]; exact (hp _).trans (half_shift j)⟩
      have different : shore (v (p+13))≠shore (v p) :=
        fun eqv=>(by decide : ¬((13:Fin 26).val%2=0)) ((alternating_offset (fun t=>shore (v t)) alt p 13).mp eqv)
      cases x : shore (v p) <;> cases y : shore (v (p+13)) <;> cases z : shore (b 0) <;> simp_all
  obtain ⟨t,at0,sites⟩ := ready
  have mark (j : Fin 6) : v (visitSite t j)∈Set.range b :=
    (sites _).mpr ((by decide : ∀k,visitOffset k∈extremalSites) j)
  choose w hit using mark
  have wi : Function.Injective w := by
    intro a z eqv
    exact site_injective t (vinj ((hit a).symm.trans ((congrArg b eqv).trans (hit z))))
  let π := Equiv.ofBijective w ⟨wi,Finite.surjective_of_injective wi⟩
  have parity : ∀s : Fin 6 → Bool, (∀j,s (j+1)= !(s j)) → ∀j,s j=s 0 ↔ j.val%2=0 := by decide
  have ringParity := parity (fun u=>shore (b u)) (fun j=>flip (ring j))
  refine ⟨t,π,fun j=>(hit j).symm,?_,sites⟩
  intro j
  change (w j).val%2=0 ↔ j.val<3
  rw [←ringParity]
  change shore (b (w j))=shore (b 0) ↔ _
  rw [hit,←at0]
  exact (alternating_offset (fun u=>shore (v u)) alt t (visitOffset j)).trans (first_three j)

/-- In the original cut of the exterior cycle, the occurring ring labels
read in linear order are the five indices after the shield and the shield. -/
theorem physical_visit_order {ι : Type} (v : Fin 26 → ι) (vi : Function.Injective v)
    (b : Fin 6 → ι) (t : Fin 26) (w : Fin 6 ≃ Fin 6)
    (atSite : ∀j,v (visitSite t j)=b (w j)) (last : v 25=b 0) :
    let h:=w.symm 0
    visitSite t h=25 ∧ StrictMono (fun k : Fin 5=>visitSite t (afterShield h k)) ∧
      (∀k,v (visitSite t (afterShield h k))=b (w (afterShield h k))) := by
  intro h
  have mark : v (visitSite t h)=b 0 := by simpa [h] using atSite h
  have endSite := vi (mark.trans last.symm)
  exact ⟨endSite,chronological_after_shield t h endSite,fun k=>atSite _⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.oriented_visit_labels
