import PrimeRankFiveHexagon

namespace CubicTrap.PentagonFactor.ShieldPort
private theorem index_edge {V : Type} {G : SimpleGraph V} {v w : V}
    (p : G.Walk v w) {e : Sym2 V} (occ : e ∈ p.edges) :
    ∃n, n<p.length ∧ e=s(p.getVert n,p.getVert (n+1)) := by
  induction p with
  | nil => simp at occ
  | @cons a b d h q ih =>
    rcases List.mem_cons.mp occ with rfl|later
    · exact ⟨0,by simp,by change s(a,b)=s(a,q.getVert 0); rw [q.getVert_zero]⟩
    · obtain ⟨n,hn,eqv⟩ := ih later
      exact ⟨n+1,by simp only [SimpleGraph.Walk.length_cons]; omega,eqv⟩

/-- Number an induced hexagon from any one of its vertices, retaining its
two legal neighbours at every coordinate. -/
theorem induced_hexagon_coordinates {V : Type} (G : SimpleGraph V) (S : Set V)
    {F a : V} (inside : F∈S) (w : G.Walk a a) (cy : w.IsCycle) (len : w.length=6)
    (on : ∀ x, x∈S ↔ x∈w.support.tail)
    (induced : ∀x∈S,∀y∈S,G.Adj x y → s(x,y)∈w.edges) :
    ∃ b : Fin 6 → V, Function.Injective b ∧ b 0=F ∧
      (∀j, b j∈S) ∧ (∀j,G.Adj (b j) (b (j+1))) ∧
      (∀j x, x∈S → G.Adj (b j) x → x=b (j-1) ∨ x=b (j+1)) ∧
      (∀x∈S,∃j,b j=x) := by
  classical
  have memF := List.mem_of_mem_tail ((on F).mp inside)
  let u := w.rotate memF
  have cu : u.IsCycle := cy.rotate memF
  have ul : u.length=6 := by
    rw [←len]
    simpa only [SimpleGraph.Walk.length_edges] using (w.rotate_edges memF).perm.length_eq
  have tail (x : V) : x∈S ↔ x∈u.support.tail := (on x).trans (w.support_rotate memF).perm.mem_iff.symm
  let b (j : Fin 6) := u.getVert j.val
  have inject : Function.Injective b := by
    intro i j eqv
    apply Fin.ext
    exact cu.getVert_injOn' (show i.val ≤ u.length-1 by omega) (show j.val ≤ u.length-1 by omega) eqv
  have first : b 0=F := u.getVert_zero
  have inc (j : Fin 6) : b j∈S := by
    have mem := u.getVert_mem_support j.val
    rw [u.support_eq_cons] at mem
    rcases List.mem_cons.mp mem with eqv|rest
    · change u.getVert j.val ∈ S
      simpa only [eqv] using inside
    · exact (tail _).mpr rest
  have next (j : Fin 6) : b (j+1)=u.getVert (j.val+1) := by
    by_cases last : j.val=5
    · have endAt : j+1=0 := by omega
      rw [endAt,first,last]
      exact (u.getVert_of_length_le (by omega)).symm
    · have val : (j+1).val=j.val+1 := by omega
      simp [b,val]
  have along (j : Fin 6) : G.Adj (b j) (b (j+1)) := by
    rw [next]; exact u.adj_getVert_succ (by omega)
  refine ⟨b,inject,first,inc,along,?_,?_⟩
  · intro j x hx h
    have edge := (w.rotate_edges memF).perm.mem_iff.mpr (induced _ (inc j) _ hx h)
    obtain ⟨n,hn,eqv⟩ := index_edge u edge
    let k : Fin 6 := ⟨n,by omega⟩
    change s(b j,x)=s(b k,u.getVert (k.val+1)) at eqv
    rw [←next] at eqv
    rcases Sym2.eq_iff.mp eqv with same|flip
    · exact Or.inr ((inject same.1).symm ▸ same.2)
    · have back : k=j-1 := by have step := inject flip.1; omega
      exact Or.inl (back ▸ flip.2)
  · intro x hx
    have mem := List.mem_of_mem_tail ((tail x).mp hx)
    obtain ⟨n,eqv,nh⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp mem
    by_cases hn : n<6
    · exact ⟨⟨n,hn⟩,eqv⟩
    · have last : n=u.length := by omega
      exact ⟨0,first.trans (by simpa [last] using eqv)⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.induced_hexagon_coordinates
