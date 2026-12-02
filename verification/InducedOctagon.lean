import FourDestinationSquare
import LongTailEquality


namespace CubicTrap.HaarPentagon.FourDestinations
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange SharpRepair Alternating PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
private theorem short_cycle_edges {B : Type} (G : SimpleGraph B) {i a b : B}
    (w : G.Walk i i) (cy : w.IsCycle) (short : w.length+2<2*G.girth)
    (aOn : a∈w.support) (bOn : b∈w.support.tail) (ab : G.Adj a b) :
    s(a,b)∈w.edges := by
  classical
  by_contra off
  let c := w.rotate aOn
  have cc : c.IsCycle := cy.rotate aOn
  have len : c.length=w.length := by
    simpa only [SimpleGraph.Walk.length_edges] using (w.rotate_edges aOn).perm.length_eq
  have ib : b∈c.support := List.mem_of_mem_tail ((w.support_rotate aOn).perm.mem_iff.mpr bOn)
  have ac : s(a,b)∉c.edges := fun h => off ((w.rotate_edges aOn).perm.mem_iff.mp h)
  let L := c.takeUntil b ib
  let R := c.dropUntil b ib
  have both : L.append R=c := c.take_spec ib
  have lp : L.IsPath := cc.isPath_takeUntil ib
  have rp : R.IsPath := (both ▸ cc).isPath_of_append_right (SimpleGraph.Walk.not_nil_of_ne ab.ne)
  have nl : s(b,a)∉L.edges := fun h => ac (Sym2.eq_swap ▸ c.edges_takeUntil_subset ib h)
  have nr : s(a,b)∉R.edges := fun h => ac (c.edges_dropUntil_subset ib h)
  have lb := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk _ ((SimpleGraph.Walk.cons_isCycle_iff L ab.symm).mpr ⟨lp,nl⟩)
  have rb := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk _ ((SimpleGraph.Walk.cons_isCycle_iff R ab).mpr ⟨rp,nr⟩)
  simp only [SimpleGraph.Walk.length_cons] at lb rb
  have total := congrArg SimpleGraph.Walk.length both
  rw [SimpleGraph.Walk.length_append] at total
  have three := cy.three_le_length
  omega


private def octagon : SimpleGraph (Fin 8) where
  Adj i j := j=i+1 ∨ i=j+1
  symm _ _ h := h.symm
  loopless i := (by decide : ∀j : Fin 8,¬(j=j+1 ∨ j=j+1)) i

private def belt : octagon.Walk 0 0 :=
  .cons (v:=1) (Or.inl rfl) (.cons (v:=2) (Or.inl rfl) (.cons (v:=3) (Or.inl rfl)
    (.cons (v:=4) (Or.inl rfl) (.cons (v:=5) (Or.inl rfl) (.cons (v:=6) (Or.inl rfl)
    (.cons (v:=7) (Or.inl rfl) (.cons (v:=0) (Or.inl rfl) .nil)))))))

/-- Eight regularly spaced vertices of a cycle in a graph of girth at
least six have no additional edges between them. -/
theorem induced_octagon {V : Type} (G : SimpleGraph V) (floor : 6≤G.girth)
    (b : Fin 8 → V) (inj : Function.Injective b) (around : ∀j,G.Adj (b j) (b (j+1))) :
    ∀ i j : Fin 8, G.Adj (b i) (b j) → j=i+1 ∨ j=i-1 := by
  let H := octagon
  let w := belt
  have cy : w.IsCycle := by
    apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    exact ⟨SimpleGraph.Walk.IsPath.mk' (by decide),by decide⟩
  have src : ∀j : Fin 8,j∈w.support.tail := by decide +kernel
  let hom : H →g G := ⟨b,fun {x y} edge => by
    rcases edge with h|h
    · rw [h]; exact around x
    · rw [h]; exact (around y).symm⟩
  let v := w.map hom
  have vert (j : Fin 8) : b j∈v.support.tail := by
    have m : b j∈w.support.tail.map hom := List.mem_map_of_mem (src j)
    simpa only [v,SimpleGraph.Walk.support_map,List.map_tail] using m
  have size : v.length=8 := (SimpleGraph.Walk.length_map ..).trans (by decide : w.length=8)
  intro i j edge
  have use := short_cycle_edges G v (cy.map inj) (by omega) (List.mem_of_mem_tail (vert i)) (vert j) edge
  rw [SimpleGraph.Walk.edges_map] at use
  obtain ⟨x,xw,xe⟩ := List.mem_map.mp use
  have slots : ∀e∈w.edges, ∃k : Fin 8, e=s(k,k+1) := by decide +kernel
  obtain ⟨k,rfl⟩ := slots _ xw
  change s(b k,b (k+1))=s(b i,b j) at xe
  rcases Sym2.eq_iff.mp xe with h|h
  · exact .inl ((inj h.2).symm.trans (congrArg (fun v : Fin 8=>v+1) (inj h.1)))
  · have one := inj h.2
    have two := inj h.1
    exact .inr (by omega)

end CubicTrap.HaarPentagon.FourDestinations
#print axioms CubicTrap.HaarPentagon.FourDestinations.induced_octagon
