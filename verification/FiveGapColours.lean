import PrimeHexagonOverlap

namespace CubicTrap.HaarPentagon
open PentagonFactor
open private opposite_edges_same_colour from PrimeHexagonOverlap
variable {p : Nat} [Fact p.Prime]

/-- A five-step sector whose ends are adjacent closes to a simple hexagon.
The entering and leaving edges of the sector must have different colours. -/
theorem five_gap_end_colours_26 (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (v : Fin 26 → Block p) (vi : Function.Injective v)
    (d : Fin 26 → Fin 5) (steps : ∀j,cross r (v j) (d j)=v (j+1)) (t : Fin 26)
    (close : (frame r).quotientGraph.Adj (v t) (v (t+5))) : d t≠d (t+4) := by
  let w (j : Fin 6) := v (t+(j.val : Fin 26))
  have wi : Function.Injective w := by
    intro i j same
    exact (by decide : ∀ i j : Fin 6, (i.val : Fin 26)=(j.val : Fin 26) → i=j) i j
      (add_left_cancel (vi same))
  have along (j : Fin 26) : (frame r).quotientGraph.Adj (v j) (v (j+1)) := ⟨(v j,d j),rfl,steps j⟩
  have ring (j : Fin 6) : (frame r).quotientGraph.Adj (w j) (w (j+1)) := by
    fin_cases j
    · simpa [w] using along t
    · simpa only [w,add_assoc] using along (t+1)
    · simpa only [w,add_assoc] using along (t+2)
    · simpa only [w,add_assoc] using along (t+3)
    · simpa only [w,add_assoc] using along (t+4)
    · simpa [w] using close.symm
  let u (j : Fin 6) := w (1+j)
  have ui : Function.Injective u := fun _ _ h=>add_left_cancel (wi h)
  have edges (j : Fin 6) : (frame r).quotientGraph.Adj (u j) (u (j+1)) := by
    simpa only [u,add_assoc] using ring (1+j)
  obtain ⟨c,one,four⟩ := opposite_edges_same_colour r ord exc u ui edges
  change cross r (v (t+1)) c=v (t+2) at one
  change cross r (v (t+4)) c=v (t+5) at four
  have s1 : cross r (v (t+1)) (d (t+1))=v (t+2) := by simpa only [add_assoc] using steps (t+1)
  have s4 : cross r (v (t+4)) (d (t+4))=v (t+5) := by simpa only [add_assoc] using steps (t+4)
  have colour (a : Block p) {x y : Fin 5} (h : cross r a x=cross r a y) : x=y :=
    congrArg Prod.snd (simple_ports r ord (a,x) (a,y) rfl h)
  have rep : d (t+1)=d (t+4) := (colour _ (s1.trans one.symm)).trans (colour _ (four.trans s4.symm))
  intro same
  have back : cross r (v (t+1)) (d t)=v t := by rw [←steps t,cross_invol]
  rw [←rep] at same
  have wrong := vi ((same ▸ back).symm.trans s1)
  exact (by decide : ∀k : Fin 26,k≠k+2) t wrong

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.five_gap_end_colours_26
