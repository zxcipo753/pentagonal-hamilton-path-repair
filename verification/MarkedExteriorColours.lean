import OrderedGapPalette

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow
open scoped Classical
variable {p : Nat}

/-- Crossing into or out of a marked block along the exterior cycle
uses neither of the two colours of its incident hexagon edges. -/
theorem exterior_excludes_ring_colours (r : ZMod p) (b : Fin 6 → Block p)
    (c : Fin 6 → Fin 5) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (v : Fin 26 → Block p) (d : Fin 26 → Fin 5) (steps : ∀j,cross r (v j) (d j)=v (j+1))
    (off : ∀j i k,v j=b i → v (j+1)=b k → False) {t : Fin 26} {i : Fin 6} (atMark : v t=b i) :
    d (t-1)≠c i ∧ d (t-1)≠c (i-1) ∧ d t≠c i ∧ d t≠c (i-1) := by
  have nxt := steps t
  have prev := steps (t-1)
  rw [sub_add_cancel] at prev
  have prevR : cross r (b i) (d (t-1))=v (t-1) := by rw [←atMark,←prev,cross_invol]
  have fwd : cross r (b i) (d t)=v (t+1) := by rw [←atMark,nxt]
  have backward : cross r (b i) (c (i-1))=b (i-1) := by
    have h:=ring (i-1)
    rw [sub_add_cancel] at h
    rw [←h,cross_invol]
  have older : v ((t-1)+1)=b i := by simpa using atMark
  refine ⟨fun eqv=>off (t-1) (i+1) i ?_ older,fun eqv=>off (t-1) (i-1) i ?_ older,
    fun eqv=>off t i (i+1) atMark ?_,fun eqv=>off t i (i-1) atMark ?_⟩
  · rw [←prevR,eqv,ring]
  · rw [←prevR,eqv,backward]
  · rw [←fwd,eqv,ring]
  · rw [←fwd,eqv,backward]

/-- A central mark between two four-edge detours supplies an adjacent pair
of exterior colours, both absent from the whole ring palette. -/
theorem adjacent_outside_palette (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (v : Fin 26 → Block p) (d : Fin 26 → Fin 5) (t : Fin 26) (w : Fin 6 ≃ Fin 6)
    (sites : ∀j,v (visitSite t j)=b (w j))
    (four : ∀j, j≠2 → j≠5 → d (visitSite t j)=d (visitSite t (j+1)-1) ∧ ∀k,d (visitSite t j)≠c k)
    (near : ∀n,v n∈Set.range b → d (n-1)=d n+1 ∨ d n=d (n-1)+1) :
    ∃x y : Fin 5, (x=y+1 ∨ y=x+1) ∧ (∀k,x≠c k) ∧ (∀k,y≠c k) := by
  obtain ⟨lo,xc⟩ := four 0 (by decide) (by decide)
  obtain ⟨_,yc⟩ := four 1 (by decide) (by decide)
  have inS : v (visitSite t 1)∈Set.range b := ⟨w 1,(sites 1).symm⟩
  change d (visitSite t 0)=d (visitSite t 1-1) at lo
  exact ⟨_,_,lo ▸ near _ inS,xc,yc⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.exterior_excludes_ring_colours
#print axioms CubicTrap.HaarPentagon.adjacent_outside_palette
