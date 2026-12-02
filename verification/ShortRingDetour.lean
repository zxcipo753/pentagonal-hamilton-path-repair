import HexagonExterior

namespace CubicTrap.PentagonFactor.CycleFlow
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
variable {ι : Type}

private theorem forward_exclusions (G : SimpleGraph ι) (floor : 6≤G.girth)
    (b : Fin 6 → ι) (inj : Function.Injective b) (ring : ∀j,G.Adj (b j) (b (j+1)))
    (x y : ι) (xoff : ∀j,b j≠x) (yoff : ∀j,b j≠y) {i j : Fin 6}
    (first : G.Adj (b i) x) (middle : G.Adj x y) (last : G.Adj y (b j)) :
    j≠i+1 ∧ j≠i+2 := by
  have xout (k) := (xoff k).symm
  have yout (k) := (yoff k).symm
  have xy := middle.ne
  have yx := xy.symm
  have one : ∀k : Fin 6, k≠k+1 ∧ k+1≠k ∧ k≠k+2 ∧ k+2≠k ∧ k+1≠k+2 ∧ k+2≠k+1 := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := one i
  refine ⟨?_,?_⟩
  · rintro rfl
    let p : G.Walk x x := .cons middle (.cons last (.cons (ring i).symm (.cons first .nil)))
    have cyc : p.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      exact ⟨.mk' (by simp [SimpleGraph.Walk.support,inj.eq_iff,xoff,yoff,xout,yout,h1,h2,xy,yx]),
        by simp [SimpleGraph.Walk.support,inj.eq_iff,xoff,yoff,xout,yout,h1,h2,xy,yx]⟩
    have small:=CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk p cyc
    change G.girth≤4 at small
    omega
  · rintro rfl
    have edge : G.Adj (b (i+1)) (b (i+2)) := by simpa only [show ∀ i : Fin 6, i+1+1=i+2 by decide] using ring (i+1)
    let p : G.Walk x x := .cons middle (.cons last (.cons edge.symm (.cons (ring i).symm (.cons first .nil))))
    have cyc : p.IsCycle := by
      apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
      exact ⟨.mk' (by simp [SimpleGraph.Walk.support,inj.eq_iff,xoff,yoff,xout,yout,h1,h2,h3,h4,h5,h6,xy,yx]),
        by simp [SimpleGraph.Walk.support,inj.eq_iff,xoff,yoff,xout,yout,h1,h2,h3,h4,h5,h6,xy,yx]⟩
    have small:=CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk p cyc
    change G.girth≤5 at small
    omega

/-- A three-edge exterior detour with distinct ends on a hexagon can
only join its antipodal vertices in a graph of girth at least six. -/
theorem three_edge_antipodes (G : SimpleGraph ι) (floor : 6≤G.girth)
    (b : Fin 6 → ι) (inj : Function.Injective b) (ring : ∀j,G.Adj (b j) (b (j+1)))
    (x y : ι) (xoff : ∀j,b j≠x) (yoff : ∀j,b j≠y) {i j : Fin 6} (diff : i≠j)
    (first : G.Adj (b i) x) (middle : G.Adj x y) (last : G.Adj y (b j)) :
    j=i+3 := by
  obtain ⟨a,b'⟩ := forward_exclusions G floor b inj ring x y xoff yoff first middle last
  obtain ⟨c,d⟩ := forward_exclusions G floor b inj ring y x yoff xoff last.symm middle.symm first.symm
  exact (show ∀i j : Fin 6,i≠j → j≠i+1 → j≠i+2 → i≠j+1 → i≠j+2 → j=i+3 by decide)
    i j diff a b' c d

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.three_edge_antipodes
