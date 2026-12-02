import MarkedExteriorColours
import RimColourChart

namespace CubicTrap.HaarPentagon
open PentagonFactor PentEscape
variable {p : Nat}

/-- At the shield the trace enters at the other far port. The near
colour on the opposite side of the leaving port is already occupied
by a hexagon edge. -/
theorem marked_ingress_colour (r : ZMod p) (H : Rim (adj r) (mate r)) {i : Fin 5}
    (far : i=2 ∨ i=3) (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (ring : ∀j,cross r (b j) (c j)=b (j+1)) (v : Fin 26 → Block p) (d : Fin 26 → Fin 5)
    (spine : ∀t,cross r (v t) (d t)=v (t+1)) (off : ∀t j k,v t=b j → v (t+1)=b k → False)
    (tip : v 25=b 0)
    (sides : (c 0=(H.f 1).2 ∧ c 5=(H.f 4).2) ∨ (c 0=(H.f 4).2 ∧ c 5=(H.f 1).2))
    (out : d 25=(H.f i).2) (portNear : nextColour (d 24) (d 25)) :
    d 24=(H.f (-i)).2 := by
  obtain ⟨l,near,_,_,hi,hm,hSides⟩ := rim_colour_chart r H far
  obtain ⟨excludeA,excludeB,_,_⟩ := exterior_excludes_ring_colours r b c ring v d spine off tip
  change d 24≠c 0 at excludeA
  change d 24≠c 5 at excludeB
  have n := (near _ _).mpr portNear
  rw [out,hi] at n
  have one : l (c 0)=1 ∨ l (c 5)=1 := by
    rcases sides with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] <;> rcases hSides with ⟨a,h⟩|⟨a,h⟩ <;> simp [a,h]
  have no : l (d 24)≠1 := by
    intro eqv
    rcases one with a|b
    · exact excludeA (l.injective (eqv.trans a.symm))
    · exact excludeB (l.injective (eqv.trans b.symm))
  exact l.injective (((by unfold nextColour;decide : ∀k : Fin 5,nextColour k 2 → k≠1 → k=3) _ n no).trans hm.symm)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.marked_ingress_colour
