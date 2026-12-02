import NonsparseSpineRepair
import HexagonSpacing
import SpineSeam

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.ShieldPort.edges_chain
  CubicTrap.PentagonFactor.ShieldPort.occupied_edge_adj from HexagonSpacing
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Returning through the root pentagon closes the actual low-order
quotient spine into a simple cycle containing every occupied block.
No edge of this closed spine joins two attained blocks. -/
theorem nonsparse_failure_closed_spine (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let d := g.block (D.f 0)
    let F := g.block (H.f i)
    let Y := g.block (g.mate (D.f 4))
    let rel (x y : Block p) := g.quotientGraph.Adj x y ∧ ¬(x∈S ∧ y∈S)
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    S⊆O ∧ d∉O ∧ d∉S ∧ ∃q : List (Block p),q.Nodup ∧ q.toFinset=O.toFinset ∧
      q.head?=some Y ∧ q.getLast?=some F ∧ (d::q).Chain' rel ∧ rel F d := by
  classical
  intro g P O T S d F Y rel nd law span rank dense bad
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  have cap : Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+5 := by omega
  obtain ⟨within,_⟩ := adverse_weight_budget_general 5 (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad cap
  have form : (K++[D.f 2,D.f 3,D.f 4])++R=P := by simp [P]
  have dis := (List.nodup_append.mp (form.symm ▸ nd)).2.2
  have rootOutside : d∉O := by
    rintro ⟨u,mem,atD⟩
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g D atD
    apply dis _ mem
    have zero := List.mem_of_mem_head? (Option.mem_def.mpr head)
    have one := List.mem_of_getLast? last
    fin_cases j <;> simp [zero,one]
  have rootOff : d∉S := fun hs=>rootOutside (within hs)
  obtain ⟨L,z,run,pm,tl,atF,noDup,cover,used⟩ := nonsparse_failure_spine r ord away H D center far outer K R head last nz
    nd law span rank dense bad
  let q := blockTrace g L
  have tail : (D.f 4::L).getLast?=some z := by
    cases L with
    | nil => simp at tl
    | cons x xs => exact tl
  obtain ⟨_,hd,endQ⟩ := rooted_trace_seam g D K R L head nz nd law run.ordinary tail
  have qLast : q.getLast?=some F := endQ.trans (congrArg some atF)
  have chain : q.Chain' rel := by
    apply CubicTrap.PentagonFactor.ShieldPort.edges_chain
    intro x y edge
    have on : s(x,y)∈occupiedEdges g O \ occupiedEdges g S := by rw [←used]; exact Multiset.mem_toFinset.mpr edge
    have legal := CubicTrap.PentagonFactor.ShieldPort.occupied_edge_adj g (Finset.mem_sdiff.mp on).1
    exact ⟨legal,fun both=>(Finset.mem_sdiff.mp on).2 (occupied_edge g both.1 both.2 legal)⟩
  have front : rel d Y := ⟨⟨D.f 4,CubicTrap.PentagonFactor.rim_blocks g D 4,rfl⟩,fun both=>rootOff both.1⟩
  have close : rel F d := ⟨⟨H.f i,rfl,(congrArg g.block outer).trans (CubicTrap.PentagonFactor.rim_blocks g D 2)⟩,fun both=>rootOff both.2⟩
  refine ⟨within,rootOutside,rootOff,q,noDup,cover,hd,qLast,?_,close⟩
  obtain ⟨xs,hq⟩ := List.head?_eq_some_iff.mp (show q.head?=some Y from hd)
  rw [hq] at chain ⊢
  exact List.chain'_cons.mpr ⟨front,chain⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_failure_closed_spine
