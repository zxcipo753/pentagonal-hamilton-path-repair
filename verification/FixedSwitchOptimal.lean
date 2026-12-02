import FixedEdit41
import FixedEdit44
import FixedEdit100
import FixedSwitchExchange

namespace CubicTrap.HaarPentagon.FixedSwitch110
open Alternating Posa PosaExchange PentagonFactor PentEscape SharpRepair OriginalContact110 ElevenAtlas
open private CubicTrap.HoleSubdivision.map_budget from HoleFullProtocol
open private CubicTrap.HaarPentagon.FixedSwitch110.s1 CubicTrap.HaarPentagon.FixedSwitch110.s2
  CubicTrap.HaarPentagon.FixedSwitch110.s3 CubicTrap.HaarPentagon.FixedSwitch110.turn1
  CubicTrap.HaarPentagon.FixedSwitch110.turn2 CubicTrap.HaarPentagon.FixedSwitch110.turn3 from FixedSwitch110
private abbrev V := Vertex 11
private abbrev E := adj (3 : ZMod 11)
private abbrev h := atlasHole 3 0
set_option maxRecDepth 80000
set_option maxHeartbeats 0

private theorem start_outside_four {Q : List V} {z : V} (pm : path.Perm Q) (law : EdgeChain E Q)
    (tip : Q.head?=some z) (near : E z h=true) : ¬AtMost 4 path Q := by
  let L := Q.map lab
  have source : path.map lab=labels := by decide +kernel
  have perm : labels.Perm L := source ▸ pm.map lab
  have present : ∀x∈labels,x<110 ∧ x≠40 := by decide +kernel
  have live (x : Nat) (hx : x∈L) := present x (perm.mem_iff.mpr hx)
  have inverse : ∀u : V,vtx (lab u)=u := by decide +kernel
  have law' : EdgeChain (fun x y=>E (vtx x) (vtx y)) L := by
    apply (List.chain'_map _).mpr
    simpa only [inverse] using law
  have links {x y : Nat} (use : Uses L x y) : y∈EditSearch.admissible x := by
    have ex := live x (uses_mem use)
    have ey := live y (uses_mem_right use)
    exact EditSearch.chart_arcs ⟨x,ex.1⟩ ⟨y,ey.1⟩ ex.2 ey.2
      (uses_legal (e:=fun a b : Nat=>E (vtx a) (vtx b)) (fun x y e=> (frame (3 : ZMod 11)).symm (vtx x) (vtx y) e) law' use)
  have key : BoundedEditWalk.rejects id EditSearch.admissible EditSearch.original 4 108 none (lab z) (2^lab z) ∅=true := by
    have hits : ∀u : V,E u h=true→lab u=41 ∨ lab u=44 ∨ lab u=100 := by decide +kernel
    rcases hits _ near with a|b|c
    · rw [a]; exact EditSearch.rejected41
    · rw [b]; exact EditSearch.rejected44
    · rw [c]; exact EditSearch.rejected100
  have ndL : L.Nodup := perm.nodup_iff.mp (by decide +kernel)
  have headL : L.head?=some (lab z) := by simp [L,tip]
  have lenL : L.length=108+1 := perm.length_eq.symm.trans (by decide +kernel)
  intro cost
  apply BoundedEditWalk.budget_impossible id Function.injective_id EditSearch.admissible EditSearch.original
    ndL (fun u=>links u) EditSearch.original_sound headL lenL key
  exact source ▸ CubicTrap.HoleSubdivision.map_budget lab cost

/-- Every exposed spanning order requires at least five undirected edge
replacements from this particular input, independent of the route. -/
theorem exposed_order_five {Q : List V} {z : V} {k : Nat} (pm : path.Perm Q) (law : EdgeChain E Q)
    (cost : AtMost k path Q) (tip : IsEnd Q z) (near : E z h=true) : 5≤k := by
  by_contra! small
  obtain ⟨shared,cut,added,old,new,c,a⟩ := cost
  have affordable : AtMost 4 path Q := ⟨_,_,_,old,new,by omega,by omega⟩
  rcases tip with hd|lt
  · exact start_outside_four pm law hd near affordable
  · exact start_outside_four (pm.trans Q.reverse_perm.symm) (List.chain'_reverse.mpr
      (law.imp (fun x y e=>(frame (3 : ZMod 11)).symm _ _ e))) (by simpa using lt) near
      ⟨shared,cut,added,old,by rwa [reverse_edges],by omega,by omega⟩

/-- Even when both sets of rotations are unrestricted, the combined number
of rotations and the size of the intermediate exchange is at least five. -/
theorem optimal_protocol_lower {p q z : List V} {u : V} {a b k : Nat} (pre : Rotations E a path p)
    (pm : p.Perm q) (swap : AtMost k p q) (post : Rotations E b q z) (law : EdgeChain E z)
    (tip : IsEnd z u) (near : E u h=true) : 5≤a+k+b :=
  exposed_order_five ((reach_perm pre.reach).symm.trans (pm.trans (reach_perm post.reach).symm)) law
    (budget_trans (budget_trans pre.budget swap) post.budget) tip near

theorem at_least_three_rotations {p q z : List V} {u : V} {a b k : Nat} (pre : Rotations E a path p)
    (pm : p.Perm q) (swap : AtMost k p q) (budget : k≤2) (post : Rotations E b q z)
    (law : EdgeChain E z) (tip : IsEnd z u) (near : E u h=true) : 3≤a+b := by
  have bound := optimal_protocol_lower pre pm swap post law tip near
  omega

def preparedAfterThree := CubicTrap.HaarPentagon.FixedSwitch110.s3.map vtx
def exposedAfterExchange := preparedAfterThree.take 42 ++
  (preparedAfterThree.drop 70 ++ ((preparedAfterThree.drop 42).take 28).reverse)
private abbrev A := preparedAfterThree
private abbrev Z := exposedAfterExchange

theorem physical_edge_changes :
    edges preparedAfterThree - edges exposedAfterExchange = {s(vtx 12,vtx 57)} + {s(vtx 41,vtx 56)} ∧
    edges exposedAfterExchange - edges preparedAfterThree = {s(vtx 11,vtx 12)} + {s(vtx 56,vtx 57)} :=
  by decide +kernel


/-- The first three turns in the five-turn route, followed by a two-edge
exchange and no further rotation, expose vertex 41. -/
theorem three_turns_two_edges : ∃A Z : List V,Rotations E 3 path A ∧ A.Perm Z ∧ AtMost 2 A Z ∧
    EdgeChain E Z ∧ Z.getLast?=some (vtx 41) ∧ E (vtx 41) h=true := by
  have q1 : (CubicTrap.HaarPentagon.FixedSwitch110.s1.map vtx).reverse∈rightMoves E path.reverse := by
    simpa [path] using CubicTrap.HaarPentagon.FixedSwitch110.turn1
  have r1 : Rotations E 1 path (CubicTrap.HaarPentagon.FixedSwitch110.s1.map vtx) := by
    simpa using (Rotations.left Rotations.start q1)
  have q2 : (CubicTrap.HaarPentagon.FixedSwitch110.s2.map vtx).reverse∈rightMoves E
      (CubicTrap.HaarPentagon.FixedSwitch110.s1.map vtx).reverse := by simpa using CubicTrap.HaarPentagon.FixedSwitch110.turn2
  have r2 : Rotations E 2 path (CubicTrap.HaarPentagon.FixedSwitch110.s2.map vtx) := by simpa using (Rotations.left r1 q2)
  have low : edges A=(edges A∩edges Z)+(edges A-edges Z) := by rw [add_comm]; exact (Multiset.sub_add_inter ..).symm
  have high : edges Z=(edges A∩edges Z)+(edges Z-edges A) := by
    rw [Multiset.inter_comm,add_comm]; exact (Multiset.sub_add_inter ..).symm
  refine ⟨A,Z,r2.right CubicTrap.HaarPentagon.FixedSwitch110.turn3,by decide +kernel,
    ⟨_,_,_,low,high,by decide +kernel,by decide +kernel⟩,?_,by decide +kernel,by decide +kernel⟩
  change Z.Chain' _
  decide +kernel

end CubicTrap.HaarPentagon.FixedSwitch110
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.optimal_protocol_lower
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.three_turns_two_edges
