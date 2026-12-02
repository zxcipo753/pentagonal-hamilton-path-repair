import PrimeHexagonOverlap

namespace CubicTrap.HaarPentagon
open PentagonFactor
open private opposite_edges_same_colour from PrimeHexagonOverlap
variable {p : Nat} [Fact p.Prime]

/-- Translation by three sites preserves each matching colour of a simple
hexagon at a nonexceptional prime. -/
theorem opposite_hexagon_colours (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (bi : Function.Injective b)
    (ring : ∀j,(frame r).quotientGraph.Adj (b j) (b (j+1))) (t : Fin 6) :
    ∃c : Fin 5, cross r (b t) c=b (t+1) ∧ cross r (b (t+3)) c=b (t+4) := by
  let u (j : Fin 6) := b (t+j)
  have ui : Function.Injective u := fun _ _ e=>add_left_cancel (bi e)
  have ur (j : Fin 6) : (frame r).quotientGraph.Adj (u j) (u (j+1)) := by
    simpa only [u,add_assoc] using ring (t+j)
  simpa only [u,add_zero] using opposite_edges_same_colour r ord exc u ui ur

private theorem cross_inj_colour (r : ZMod p) (ord : orderOf r=5) (b : Block p) {c d : Fin 5}
    (eqv : cross r b c=cross r b d) : c=d :=
  congrArg Prod.snd (simple_ports r ord (b,c) (b,d) rfl eqv)

/-- The four-edge exterior route between b0 and b2 has colour word
T,B,A,T when the intervening ring colours are A,B. The two end
colours T avoid every colour on the original hexagon. -/
theorem four_edge_detour_colours (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p)
    (bi : Function.Injective b) (c : Fin 6 → Fin 5)
    (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (x y z : Block p) (outside : ∀j,b j≠x ∧ b j≠y ∧ b j≠z)
    (diff : x≠y ∧ x≠z ∧ y≠z)
    (first : (frame r).quotientGraph.Adj (b 0) x)
    (next : (frame r).quotientGraph.Adj x y) (third : (frame r).quotientGraph.Adj y z)
    (last : (frame r).quotientGraph.Adj z (b 2)) :
    ∃t : Fin 5, (∀j,t≠c j) ∧ cross r (b 0) t=x ∧
      cross r x (c 1)=y ∧ cross r y (c 0)=z ∧ cross r z t=b 2 := by
  let v : Fin 6 → Block p := ![b 0,b 1,b 2,z,y,x]
  have xoff := fun j=>(outside j).1
  have yoff := fun j=>(outside j).2.1
  have zoff := fun j=>(outside j).2.2
  have ox := fun j=>(xoff j).symm
  have oy := fun j=>(yoff j).symm
  have oz := fun j=>(zoff j).symm
  obtain ⟨xy,xz,yz⟩ := diff
  have yx:=xy.symm
  have zx:=xz.symm
  have zy:=yz.symm
  have vi : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v,bi.eq_iff]
  have arc (j : Fin 6) : (frame r).quotientGraph.Adj (b j) (b (j+1)) := ⟨(b j,c j),rfl,ring j⟩
  have seg (j : Fin 6) : (frame r).quotientGraph.Adj (v j) (v (j+1)) := by
    fin_cases j
    · exact arc 0
    · exact arc 1
    · exact last.symm
    · exact third.symm
    · exact next.symm
    · exact first.symm
  have per (j : Fin 6) : c j=c (j+3) := by
    obtain ⟨d,h,k⟩ := opposite_hexagon_colours r ord exc b bi arc j
    have one := cross_inj_colour r ord _ ((ring j).trans h.symm)
    have sec := cross_inj_colour r ord _ (k.trans (by simpa only [add_assoc] using (ring (j+3)).symm))
    exact one.trans sec
  obtain ⟨d,d0,d3⟩ := opposite_hexagon_colours r ord exc v vi seg 0
  obtain ⟨e,e1,e4⟩ := opposite_hexagon_colours r ord exc v vi seg 1
  obtain ⟨t,t2,t5⟩ := opposite_hexagon_colours r ord exc v vi seg 2
  change cross r (b 0) d=b 1 at d0
  change cross r z d=y at d3
  change cross r (b 1) e=b 2 at e1
  change cross r y e=x at e4
  change cross r (b 2) t=z at t2
  change cross r x t=b 0 at t5
  have ed : d=c 0 := cross_inj_colour r ord _ (d0.trans (ring 0).symm)
  have ee : e=c 1 := cross_inj_colour r ord _ (e1.trans (ring 1).symm)
  have back (s k : Block p) (a : Fin 5) (ok : cross r s a=k) : cross r k a=s := by rw [←ok,cross_invol]
  have tx := back _ _ _ t5
  have tz := back _ _ _ t2
  have tc0 : t≠c 0 := fun eqv=>xoff 1 ((ring 0).symm.trans (eqv ▸ tx))
  have tc2 : t≠c 2 := fun eqv=>zoff 3 ((ring 2).symm.trans (eqv ▸ t2))
  have tc1 : t≠c 1 := by
    intro eqv
    have h : cross r (b 2) (c 1)=b 1 := back _ _ _ (ring 1)
    exact zoff 1 (h.symm.trans (eqv ▸ t2))
  refine ⟨t,?_,tx,ee ▸ back _ _ _ e4,ed ▸ back _ _ _ d3,tz⟩
  intro j
  fin_cases j
  · exact tc0
  · exact tc1
  · exact tc2
  · exact (per 0) ▸ tc0
  · exact (per 1) ▸ tc1
  · exact (per 2) ▸ tc2

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_edge_detour_colours
