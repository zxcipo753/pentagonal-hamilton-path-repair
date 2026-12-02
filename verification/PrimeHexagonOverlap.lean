import ShortRingDetour
import HaarCircuitGeometry
import PrimeRankFour

namespace CubicTrap.HaarPentagon
open PentagonFactor
variable {p : Nat} [Fact p.Prime]

private theorem opposite_edges_same_colour (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (inj : Function.Injective b)
    (ring : ∀j,(frame r).quotientGraph.Adj (b j) (b (j+1))) :
    ∃c : Fin 5,cross r (b 0) c=b 1 ∧ cross r (b 3) c=b 4 := by
  have step (t : Fin 6) : ∃c : Fin 5,cross r (b t) c=b (t+1) := by
    obtain ⟨⟨v,c⟩,atV,link⟩:=ring t
    change v=b t at atV
    subst v
    exact ⟨c,link⟩
  choose c edge using step
  have diff (t : Fin 6) : t≠t+1+1 := by revert t; decide
  have nb (t : Fin 6) : c t≠c (t+1) := by
    intro eqv
    have back:=edge (t+1)
    rw [←edge t,←eqv,cross_invol] at back
    exact diff t (inj back)
  have balance := ColourNorm.three_sum_members r ord exc (c 0) (c 2) (c 4) (c 1) (c 3) (c 5)
    (hexagon_voltage r b c edge) (c 0) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at balance
  have opposite := (balance.resolve_left (nb 0)).resolve_right (nb 5).symm
  exact ⟨c 0,edge 0,opposite ▸ edge 3⟩

/-- At the nonexceptional primes a simple hexagon sharing the first
three successive edges of another must also share the fourth vertex after
the start. Opposite edges have the same matching colour. -/
theorem good_hexagon_next_forced (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b v : Fin 6 → Block p)
    (bi : Function.Injective b) (vi : Function.Injective v)
    (ring : ∀j,(frame r).quotientGraph.Adj (b j) (b (j+1)))
    (path : ∀j,(frame r).quotientGraph.Adj (v j) (v (j+1)))
    (start : b 0=v 0) (next : b 1=v 1) (far : b 3=v 3) : b 4=v 4 := by
  obtain ⟨a,ac,an⟩:=opposite_edges_same_colour r ord exc b bi ring
  obtain ⟨d,dc,dn⟩:=opposite_edges_same_colour r ord exc v vi path
  have eqn : a=d := by
    have proj : (frame r).block ((frame r).mate (b 0,a))=(frame r).block ((frame r).mate (b 0,d)) := by
      change cross r (b 0) a=cross r (b 0) d
      rw [ac,next,start,dc]
    exact congrArg Prod.snd (simple_ports r ord (b 0,a) (b 0,d) rfl proj)
  rw [←an,←dn,far,eqn]

private theorem no_outside_antipode (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p)
    (inj : Function.Injective b) (ring : ∀j,(frame r).quotientGraph.Adj (b j) (b (j+1)))
    (x y : Block p) (xoff : ∀j,b j≠x) (yoff : ∀j,b j≠y)
    (first : (frame r).quotientGraph.Adj (b 0) x) (middle : (frame r).quotientGraph.Adj x y)
    (last : (frame r).quotientGraph.Adj y (b 3)) : False := by
  let v : Fin 6 → Block p := ![b 0,b 1,b 2,b 3,y,x]
  have xy := middle.ne
  have yx := xy.symm
  have ox (t) := (xoff t).symm
  have oy (t) := (yoff t).symm
  have vi : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v,inj.eq_iff]
  have path : ∀j,(frame r).quotientGraph.Adj (v j) (v (j+1)) := by
    intro j
    fin_cases j
    · exact ring 0
    · exact ring 1
    · exact ring 2
    · exact last.symm
    · exact middle.symm
    · exact first.symm
  exact yoff 4 (good_hexagon_next_forced r ord exc b v inj vi ring path rfl rfl rfl)

/-- No simple three-edge path using no adjacencies between hexagon
vertices can start and end on that hexagon at the nonexceptional primes. -/
theorem good_prime_no_three (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p)
    (binj : Function.Injective b) (ring : ∀j,(frame r).quotientGraph.Adj (b j) (b (j+1)))
    (w : Fin 4 → Block p) (winj : Function.Injective w)
    (arc : ∀j : Fin 3,(frame r).quotientGraph.Adj (w j.castSucc) (w j.succ))
    (off : ∀(j : Fin 3) (i k : Fin 6),w j.castSucc=b i → w j.succ=b k → False) :
    ¬(w 0∈Set.range b ∧ w 3∈Set.range b) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have xoff (t) : b t≠w 1 := fun eqv=>off 0 i t hi.symm eqv.symm
  have yoff (t) : b t≠w 2 := fun eqv=>off 2 t j eqv.symm hj.symm
  have first : (frame r).quotientGraph.Adj (b i) (w 1) := hi ▸ arc 0
  have last : (frame r).quotientGraph.Adj (w 2) (b j) := hj ▸ arc 2
  have diff : i≠j := fun eqv=>(by decide : (0:Fin 4)≠3) (winj (hi.symm.trans ((congrArg b eqv).trans hj)))
  have floor : 6≤(frame r).quotientGraph.girth := by simpa [exc.1] using contact_quotient_girth_floor r ord
  have anti := CycleFlow.three_edge_antipodes _ floor b binj ring (w 1) (w 2) xoff yoff diff first (arc 1) last
  let u := fun t : Fin 6=>b (i+t)
  have along (t : Fin 6) : (frame r).quotientGraph.Adj (u t) (u (t+1)) := by
    simpa only [u,add_assoc] using ring (i+t)
  exact no_outside_antipode r ord exc u (fun _ _ eqv=>add_left_cancel (binj eqv)) along (w 1) (w 2)
    (fun k=>xoff (i+k)) (fun k=>yoff (i+k)) (by simpa [u] using first) (arc 1) (by simpa only [u,←anti] using last)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.good_prime_no_three
