import PentCore
import CycleContact

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- The first departure from the initial block on a directed segment puts
the matching partner of a port of that block on the remainder of the segment. -/
private theorem first_crossing (g : Frame α ι e) {x : α} {R : List α}
    (law : EdgeChain e (x::R)) (other : ∃t∈R,g.block t≠g.block x) :
    ∃u,g.block u=g.block x ∧ g.mate u∈R := by
  induction R generalizing x with
  | nil => simp at other
  | cons y R ih =>
    rcases (g.adj x y).mp (List.chain'_cons.mp law).1 with crossed|⟨same,_⟩
    · exact ⟨x,rfl,by simp [crossed]⟩
    · obtain ⟨t,inside,diff⟩ := other
      have past : t∈R := (List.mem_cons.mp inside).resolve_left (fun eqv=>diff ((congrArg g.block eqv).trans same.symm))
      obtain ⟨u,loc,mem⟩ := ih (List.chain'_cons.mp law).2 ⟨t,past,fun eqv=>diff (eqv.trans same.symm)⟩
      exact ⟨u,loc.trans same.symm,List.mem_cons_of_mem _ mem⟩

private theorem half_paths (g : Frame α ι e) {L R : List α} {x : α} (law : EdgeChain e (L++x::R)) :
    EdgeChain e (x::L.reverse) ∧ EdgeChain e (x::R) := by
  have left : EdgeChain e ((L++[x])++R) := by simpa using law
  have rev := List.chain'_reverse.mpr ((List.chain'_append.mp left).1.imp (fun _ _ edge=>g.symm _ _ edge))
  exact ⟨by simpa [List.reverse_append] using rev,(List.chain'_append.mp law).2.1⟩

/-- A block occupied by the path has an occupied neighbour as soon as
another block occurs in that path. -/
theorem occupied_block_neighbour (g : Frame α ι e) {P : List α} {b : ι}
    (legal : EdgeChain e P) (atB : ∃x∈P,g.block x=b) (other : ∃x∈P,g.block x≠b) :
    ∃c,(∃x∈P,g.block x=c) ∧ g.quotientGraph.Adj b c := by
  obtain ⟨x,atX,rfl⟩ := atB
  obtain ⟨L,R,rfl⟩ := List.append_of_mem atX
  obtain ⟨a,inside,diff⟩ := other
  obtain ⟨left,right⟩ := half_paths g legal
  rcases List.mem_append.mp inside with l|r
  · obtain ⟨u,loc,seen⟩ := first_crossing g left ⟨a,List.mem_reverse.mpr l,diff⟩
    exact ⟨_,⟨_,List.mem_append_left _ (List.mem_reverse.mp seen),rfl⟩,u,loc,rfl⟩
  · have m := (List.mem_cons.mp r).resolve_left (fun eqv=>diff (congrArg g.block eqv))
    obtain ⟨u,loc,seen⟩ := first_crossing g right ⟨a,m,diff⟩
    exact ⟨_,⟨_,List.mem_append_right _ (List.mem_cons_of_mem _ seen),rfl⟩,u,loc,rfl⟩

/-- At an occupied block containing neither endpoint, the first exits on
the two sides of any chosen occurrence lead to distinct occupied blocks.
The outside partners lie on disjoint sides of a simple vertex ordering,
and a simple quotient has at most one port to each neighbouring block. -/
theorem occupied_block_two_neighbours (g : Frame α ι e) (simple : g.simplePorts)
    {P : List α} {b : ι} {r d : α} (nd : P.Nodup) (legal : EdgeChain e P)
    (head : P.head?=some r) (last : P.getLast?=some d) (atB : ∃x∈P,g.block x=b)
    (nonfirst : b≠g.block r) (nonlast : b≠g.block d) :
    ∃c j,c≠j ∧ (∃x∈P,g.block x=c) ∧ (∃x∈P,g.block x=j) ∧
      g.quotientGraph.Adj b c ∧ g.quotientGraph.Adj b j := by
  obtain ⟨x,atX,rfl⟩ := atB
  obtain ⟨L,R,rfl⟩ := List.append_of_mem atX
  obtain ⟨left,right⟩ := half_paths g legal
  have ln : L≠[] := by
    rintro rfl
    exact nonfirst (congrArg g.block (by simpa using head : x=r))
  have rn : R≠[] := by
    rintro rfl
    exact nonlast (congrArg g.block (by simpa using last : x=d))
  have hl : r∈L := List.mem_of_mem_head? (Option.mem_def.mpr (by rwa [List.head?_append_of_ne_nil L ln] at head))
  have hd : d∈R := List.mem_of_getLast? (by simpa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x R),
    List.getLast?_cons, List.getLast?_eq_getLast rn] using last)
  obtain ⟨u,ui,up⟩ := first_crossing g left ⟨r,List.mem_reverse.mpr hl,Ne.symm nonfirst⟩
  obtain ⟨v,vi,vp⟩ := first_crossing g right ⟨d,hd,Ne.symm nonlast⟩
  have ul : g.mate u∈L := List.mem_reverse.mp up
  have vr : g.mate v∈x::R := List.mem_cons_of_mem x vp
  refine ⟨_,_,?_,⟨_,List.mem_append_left _ ul,rfl⟩,⟨_,List.mem_append_right _ vr,rfl⟩,⟨u,ui,rfl⟩,v,vi,rfl⟩
  intro eqv
  have same := simple u v (ui.trans vi.symm) eqv
  exact (List.nodup_append.mp nd).2.2 ul (same ▸ vr)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.occupied_block_neighbour
#print axioms CubicTrap.PentagonFactor.ShieldPort.occupied_block_two_neighbours
