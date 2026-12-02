import OccupiedSpine

namespace CubicTrap.PentagonFactor.ShieldPort
variable {α ι : Type} {e : α → α → Bool}

/-- The intrinsic edge set of a labelled induced hexagon. -/
theorem induced_ring_edges [Fintype ι] (g : Frame α ι e) (S : Set ι) (b : Fin 6 → ι)
    (inc : ∀j,b j∈S) (along : ∀j,g.quotientGraph.Adj (b j) (b (j+1)))
    (pair : ∀j v,v∈S → g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    (onto : ∀v∈S,∃j,b j=v) : occupiedEdges g S = sixSides b := by
  classical
  ext d
  constructor
  · intro mem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    induction k using Sym2.inductionOn with
    | hf a c =>
      have raw : s(a,c)∈(g.quotientGraph.induce S).edgeSet := Set.mem_toFinset.mp hk
      have edge : g.quotientGraph.Adj a.val c.val := raw
      obtain ⟨j,hj⟩ := onto a.val a.property
      rw [←hj] at edge
      change s(a.val,c.val)∈sixSides b
      rw [←hj]
      rcases pair j c.val c.property edge with before|after
      · rw [before,Sym2.eq_swap]
        exact Finset.mem_image.mpr ⟨j-1,Finset.mem_univ _,by simp⟩
      · rw [after]
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro mem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    exact occupied_edge g (inc j) (inc (j+1)) (along j)

end CubicTrap.PentagonFactor.ShieldPort
