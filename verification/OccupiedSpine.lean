import TailBlockTrace

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair
open scoped Classical
variable {α ι : Type} {e : α → α → Bool}

/-- Undirected edges of the quotient induced on O, with their original block labels. -/
noncomputable def occupiedEdges [Fintype ι] (g : Frame α ι e) (O : Set ι) : Finset (Sym2 ι) :=
  ((g.quotientGraph.induce O).edgeSet.toFinset).image (Sym2.map Subtype.val)

theorem occupiedEdges_card [Fintype ι] (g : Frame α ι e) (O : Set ι) :
    (occupiedEdges g O).card=Nat.card (g.quotientGraph.induce O).edgeSet := by
  classical
  rw [occupiedEdges,Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

theorem occupied_edge [Fintype ι] (g : Frame α ι e) {O : Set ι} {x y : ι}
    (hx : x∈O) (hy : y∈O) (ed : g.quotientGraph.Adj x y) : s(x,y)∈occupiedEdges g O := by
  classical
  exact Finset.mem_image.mpr ⟨s((⟨x,hx⟩ : O),(⟨y,hy⟩ : O)),Set.mem_toFinset.mpr ed,rfl⟩

/-- If a simple physical path avoids a full cycle-rank budget of quotient
edges, it visits each occupied block in just one interval, and traverses
every other edge of the induced quotient. -/
theorem unused_edges_force_spine [Fintype ι] [DecidableEq ι] (g : Frame α ι e)
    (simple : g.simplePorts) {L : List α} (nz : L≠[]) (nd : L.Nodup) (law : EdgeChain e L)
    (O : Set ι) (covers : ∀v,v∈O ↔ ∃x∈L,g.block x=v)
    (C : Finset (Sym2 ι)) (sub : C⊆occupiedEdges g O)
    (avoid : ∀z∈C,z∉edges (blockTrace g L))
    (rank : Nat.card (g.quotientGraph.induce O).edgeSet+1=Nat.card O+C.card) :
    (blockTrace g L).Nodup ∧ (blockTrace g L).toFinset=O.toFinset ∧
      (edges (blockTrace g L)).toFinset=occupiedEdges g O \ C := by
  classical
  let q := blockTrace g L
  let used := (edges q).toFinset
  let rem := occupiedEdges g O \ C
  have visits : q.toFinset=O.toFinset := by
    ext v
    simpa only [List.mem_toFinset,Set.mem_toFinset] using (blockTrace_visits g v L).trans (covers v).symm
  have contained : used⊆rem := by
    intro d hd
    have hq : d∈edges (blockTrace g L) := Multiset.mem_toFinset.mp hd
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,fun h=>avoid d h hq⟩
    rw [blockTrace_edges g L law,projectedMatching] at hq
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hq
    induction z using Sym2.inductionOn with
    | hf x y =>
      obtain ⟨use,matched⟩ := Multiset.mem_filter.mp hz
      obtain rfl := (marked_pair _ g.invol _ _).mp matched
      exact occupied_edge g ((covers _).mpr ⟨_,uses_mem use,rfl⟩)
        ((covers _).mpr ⟨_,uses_mem_right use,rfl⟩) ⟨x,rfl,rfl⟩
  have nonempty : q≠[] := by cases L <;> simp_all [q,blockTrace]
  have pos := List.length_pos_iff.mpr nonempty
  have quota := Finset.card_sdiff_add_card_eq_card sub
  rw [occupiedEdges_card] at quota
  have er : rem.card+C.card=Nat.card (g.quotientGraph.induce O).edgeSet := quota
  have edgeCount : used.card=q.length-1 := by
    rw [show used=(edges q).toFinset from rfl,Multiset.toFinset_card_of_nodup (trace_edges_nodup g simple L nd law),edges_card]
  have vc : q.toFinset.card=Nat.card O := visits ▸ (Set.ncard_eq_toFinset_card' O).symm
  have le := Finset.card_le_card contained
  have ge := List.toFinset_card_le (l:=q)
  have equal : q.toFinset.card=q.length := by omega
  have exactSize : rem.card≤used.card := by omega
  exact ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp equal,visits,Finset.eq_of_subset_of_card_le contained exactSize⟩

/-- The six sides of a simple quotient hexagon, with the original block labels. -/
noncomputable def sixSides (b : Fin 6 → ι) : Finset (Sym2 ι) :=
  Finset.univ.image (fun j=>s(b j,b (j+1)))

theorem sixSides_card (b : Fin 6 → ι) (inj : Function.Injective b) : (sixSides b).card=6 := by
  classical
  rw [sixSides,Finset.card_image_of_injective]
  · decide
  · intro j k eqv
    rcases Sym2.eq_iff.mp eqv with same|flip
    · exact inj same.1
    · have one := inj flip.1
      have two := inj flip.2
      exact False.elim ((by decide : ∀a c : Fin 6,a=c+1 → a+1≠c) j k one two)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.unused_edges_force_spine
