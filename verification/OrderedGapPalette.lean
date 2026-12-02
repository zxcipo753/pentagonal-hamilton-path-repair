import ExtremalVisitLabels
import PhysicalFourGaps
import FiveGapColours
import TwentyFourBlockRepair

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow
open scoped Classical
variable {p : Nat} [Fact p.Prime]

/-- Ordered, physically coloured equality case. The coordinates on the
exterior cycle preserve orientation. The four short gaps join equal
external colours; a long gap with adjacent ring ends joins distinct colours. -/
theorem ordered_gap_palette (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (bi : Function.Injective b)
    (c : Fin 6 → Fin 5) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (v : Fin 26 → Block p) (vi : Function.Injective v)
    (d : Fin 26 → Fin 5) (steps : ∀j,cross r (v j) (d j)=v (j+1))
    (off : ∀j i k,v j=b i → v (j+1)=b k → False) (visits : ∀k,∃j,v j=b k) :
    ∃t : Fin 26, ∃w : Fin 6 ≃ Fin 6, (∀j,v (visitSite t j)=b (w j)) ∧
      (∀j,(w j).val%2=0 ↔ j.val<3) ∧
      (∀j, j≠2 → j≠5 → d (visitSite t j)=d (visitSite t (j+1)-1) ∧ ∀k,d (visitSite t j)≠c k) ∧
      (∀j, j=2 ∨ j=5 → (frame r).quotientGraph.Adj (b (w j)) (b (w (j+1))) →
        d (visitSite t j)≠d (visitSite t (j+1)-1)) := by
  classical
  let G := (frame r).quotientGraph
  have edges (j) : G.Adj (b j) (b (j+1)) := ⟨(b j,c j),rfl,ring j⟩
  have cycle (j) : G.Adj (v j) (v (j+1)) := ⟨(v j,d j),rfl,steps j⟩
  have floor : 6≤G.girth := by simpa [exc.1,G] using contact_quotient_girth_floor r ord
  have flips {x y : Block p} (edge : G.Adj x y) : y.1= !x.1 := by
    obtain ⟨u,src,dst⟩ := edge
    rw [←src,←dst]
    rfl
  have phases := extremal_hexagon_visits G b bi edges v vi cycle off visits Prod.fst flips (by
    intro w wi arc avoid
    exact four_ring_window G floor b bi edges w wi arc avoid
      (good_prime_no_three r ord exc b bi edges w wi arc avoid))
  obtain ⟨t,w,atSite,parity,sites⟩ := oriented_visit_labels G b edges v vi cycle Prod.fst flips phases
  refine ⟨t,w,atSite,parity,?_,?_⟩
  · intro j a h
    have next : visitSite t (j+1)=visitSite t j+4 :=
      (by decide : ∀t : Fin 26,∀j : Fin 6,j≠2 → j≠5 → visitSite t (j+1)=visitSite t j+4) t j a h
    have bypass (k : Fin 26) (sm : k=1 ∨ k=2 ∨ k=3) : v (visitSite t j+k)∉Set.range b := by
      have ex := (by decide : ∀j : Fin 6,j≠2 → j≠5 → ∀k : Fin 26,k=1 ∨ k=2 ∨ k=3 → visitOffset j+k∉extremalSites) j a h k sm
      simpa only [visitSite,add_assoc,sites] using ex
    obtain ⟨edge,new⟩ := four_gap_colours_26 r ord exc b bi c ring v vi d steps (visitSite t j)
      (w j) (w (j+1)) (atSite j) (next ▸ atSite (j+1)) (bypass 1 (by simp))
      (bypass 2 (by simp)) (bypass 3 (by simp))
    exact ⟨by rw [next,show visitSite t j+4-1=visitSite t j+3 by ring];exact edge,new⟩
  · intro j hj contact
    have next : visitSite t (j+1)=visitSite t j+5 :=
      (by decide : ∀t : Fin 26,∀j : Fin 6,j=2 ∨ j=5 → visitSite t (j+1)=visitSite t j+5) t j hj
    have link : G.Adj (v (visitSite t j)) (v (visitSite t j+5)) := by rw [←next,atSite,atSite]; exact contact
    rw [next,show visitSite t j+5-1=visitSite t j+4 by ring]
    exact five_gap_end_colours_26 r ord exc v vi d steps _ link

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.ordered_gap_palette
