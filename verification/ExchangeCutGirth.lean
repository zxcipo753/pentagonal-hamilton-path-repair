import PaletteDistance
import PentCore
import MatchingDifference

namespace CubicTrap.PentagonFactor
open scoped Classical
open private CubicTrap.PaletteDistance.crossing from PaletteDistance

/-- The unordered edge joins differently coloured vertices. -/
def cutEdge {V : Type} (s : V → Bool) (a : Sym2 V) := CubicTrap.PaletteDistance.crossing s a = true

/-- A nonempty simple edge multiset meeting every cut evenly contains a
cycle. Its cardinality bounds the girth of any graph containing it. -/
theorem girth_of_even_cuts {V : Type} (G : SimpleGraph V) (D : Multiset (Sym2 V))
    (nd : D.Nodup) (nonempty : D ≠ 0) (sub : ∀ a∈D, a∈G.edgeSet)
    (parity : ∀ s : V → Bool, Even (D.countP (cutEdge s))) :
    G.girth ≤ D.card := by
  classical
  let H := SimpleGraph.fromEdgeSet {a | a∈D}
  have es : H.edgeSet = {a | a∈D} := by
    ext a
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨And.left,fun ha => ⟨ha,G.not_isDiag_of_mem_edgeSet (sub a ha)⟩⟩
  have le : H ≤ G := by
    intro a b hab
    exact sub _ (show s(a,b)∈{t | t∈D} by rw [←es]; exact hab)
  have cyclic : ¬ H.IsAcyclic := by
    intro ac
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero nonempty
    induction a using Sym2.inductionOn with
    | hf u v =>
      have huv : H.Adj u v := by
        rw [← SimpleGraph.mem_edgeSet,es]
        exact ha
      have bridge := (SimpleGraph.isBridge_iff.mp ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp ac) huv)).2
      let K := H.deleteEdges {s(u,v)}
      let col (x : V) : Bool := decide (K.Reachable u x)
      have uv : cutEdge col s(u,v) := by
        change xor (decide (K.Reachable u u)) (decide (K.Reachable u v)) = true
        simp [show ¬K.Reachable u v from bridge, show K.Reachable u u from .refl _]
      have iffCut : ∀a∈D, cutEdge col a ↔ s(u,v)=a := by
        intro t ht
        induction t using Sym2.inductionOn with
        | hf x y =>
          by_cases heq : s(u,v)=s(x,y)
          · exact ⟨fun _=>heq,fun _=>heq ▸ uv⟩
          · have hxy : H.Adj x y := by
              rw [← SimpleGraph.mem_edgeSet,es]
              exact ht
            have adj : K.Adj x y := (SimpleGraph.deleteEdges_adj).mpr ⟨hxy,by simpa [eq_comm] using heq⟩
            have same : K.Reachable u x ↔ K.Reachable u y :=
              ⟨fun h=> h.trans adj.reachable,fun h=> h.trans adj.symm.reachable⟩
            change (xor (decide (K.Reachable u x)) (decide (K.Reachable u y)) = true) ↔ _
            simp [propext same, heq]
      have eqv := Multiset.countP_congr (s:=D) (s':=D) rfl (fun a ha=>propext (iffCut a ha))
      have one : D.count s(u,v)=1 := Multiset.count_eq_one_of_mem nd ha
      have h := parity col
      change Even (D.countP (cutEdge col)) at h
      rw [eqv] at h
      change Even (D.count s(u,v)) at h
      rw [one] at h
      exact (by decide : ¬Even (1:Nat)) h
  obtain ⟨v,w,cy,wlen⟩ := SimpleGraph.exists_girth_eq_length.mpr cyclic
  have cover : w.edges.toFinset ⊆ D.toFinset := by
    intro a ha
    apply Multiset.mem_toFinset.mpr
    have mem := w.edges_subset_edgeSet (List.mem_toFinset.mp ha)
    rwa [es] at mem
  have size := Finset.card_le_card cover
  rw [List.toFinset_card_of_nodup cy.edges_nodup,SimpleGraph.Walk.length_edges,
    Multiset.toFinset_card_of_nodup nd] at size
  exact (SimpleGraph.girth_anti le cyclic).trans (wlen ▸ size)

end CubicTrap.PentagonFactor
