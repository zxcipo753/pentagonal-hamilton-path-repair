import NonsparseSplitCycles
import OrderedBlockChunks

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.CycleFlow.side_witness from RankSixSpine
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- In a single reachable physical order, the strict tail has the
prescribed residual trace and ends at the marked vertex itself. -/
theorem failure_marked_tip_order (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    (∀v∈S,¬SparseTerminal g (H.f i) T (D.f 4) v) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∃ (b : Fin 6 → Block p) (port : Fin 6 → Vertex p) (L : List (Vertex p)),
      Function.Injective b ∧ b 0=g.block (H.f i) ∧ (∀j,b j∈S) ∧ (∀v∈S,∃j,b j=v) ∧
      (∀j,g.block (port j)=b j) ∧ (∀j,g.block (g.mate (port j))=b (j+1)) ∧
      ((port 0=H.f 1 ∧ g.mate (port 5)=H.f 4) ∨ (port 0=H.f 4 ∧ g.mate (port 5)=H.f 1)) ∧
      ShieldRoot g (H.f i) T (D.f 4::L) ∧ L.Perm R ∧ (D.f 4::L).getLast?=some (H.f i) ∧
      (blockTrace g L).Nodup ∧ (blockTrace g L).toFinset=O.toFinset ∧
      (edges (blockTrace g L)).toFinset=occupiedEdges g O \ occupiedEdges g S ∧
      (∀j k, (b j,k)∈L) ∧ (∀j,j≠0 → ∃u,g.block u=b j ∧ g.mate u∉T) := by
  classical
  intro g P O T S nd law span rank dense bad
  obtain ⟨budget,b,inj,shield,inc,along,pair,onto⟩ := nonsparse_failure_hexagon r ord away H D center far outer K R
    head last nz nd law span rank dense bad
  choose port src dst using along
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  have simple := simple_ports r ord

  obtain ⟨noHole,_⟩ := equality_hole_block_prefix (graph r) g simple (fun _ _=>Iff.rfl) H D center far outer K R
    head last nz nd law span safe bad budget.le b inj shield (fun j=>⟨port j,src j,dst j⟩) (fun j _=>pair j) inc (fun j _=>dense _ (inc j))
  obtain ⟨Q,⟨run,z,tip,bz⟩,low,_⟩ := rank_six_consecutive_rims (graph r) g simple (fun _ _=>Iff.rfl) H D
    center far outer K R head last nz nd law span safe bad budget.le b inj shield pair port src dst inc (fun j _=>dense _ (inc j))
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core (graph r) g simple (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  have seq : (K++[D.f 2,D.f 3])++T=P := by simp [T,P]
  have nt := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (seq.symm ▸ law)).2.1
  have row (j) := CubicTrap.PentagonFactor.rim_blocks g H j
  have F : g.block (H.f i)∈S := shield ▸ inc 0
  have off : g.block (H.f 0)≠g.block (D.f 4) := fun eqv=>
    (whole _ F).1 (((row i).trans eqv).trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have full (j : Fin 5) : H.f j∈T := by
    apply List.mem_cons_of_mem
    apply (whole _ F).2 _ ((row j).trans (row i).symm)
    intro eqv
    exact g.outside (H.f 0) ((congrArg g.block center).trans ((congrArg g.block eqv.symm).trans (row j)))
  have hole : g.mate (H.f 0)∉T := by
    change mate r (H.f 0)∉T
    rw [center]
    exact fun hm=>(span h).mp (seq ▸ List.mem_append_right _ hm) rfl
  have absent : g.mate (H.f i)∉T := by
    change mate r (H.f i)∉T
    rw [outer]
    exact (List.nodup_append.mp (seq.symm ▸ nd)).2.2 (by simp)
  obtain ⟨t,zt⟩ := CubicTrap.PentagonFactor.rim_surject g H ((bz.trans shield).trans (row i))
  obtain ⟨V,rv,quiet,tipV⟩ := (shield_arrival_signature g H far nt tl (show T.head?=some (D.f 4) from rfl)
    off full hole absent stuck run (zt.symm ▸ tip)).2.2.1
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp (show V.head?=some (D.f 4) from rv.ordinary.head)

  have pm : L.Perm R := (reach_perm rv.ordinary.reach).cons_inv
  have mask : sideMask g port (D.f 4::L)=(fun _=>false) := by
    funext j
    have old := congrFun low j
    have unused : ¬Uses Q (port j) (g.mate (port j)) := by simpa [sideMask] using old
    have unc : ¬Uses (D.f 4::L) (port j) (g.mate (port j)) := by
      intro use
      apply unused
      have h : s(port j,g.mate (port j))∈matchingEdges g.mate (D.f 4::L) :=
        Multiset.mem_filter.mpr ⟨use,(marked_pair g.mate g.invol ..).mpr rfl⟩
      rw [←quiet.signature] at h
      exact (Multiset.mem_filter.mp h).1
    simp [sideMask,unc]
  have nL := pm.nodup_iff.mpr (List.nodup_cons.mp nt).2
  have lL : EdgeChain (adj r) L := by
    have fullLaw := reach_path g.symm tl rv.ordinary.reach
    cases L with
    | nil => trivial
    | cons x xs => exact (List.chain'_cons.mp fullLaw).2
  have nonempty : L≠[] := by
    intro q
    subst L
    exact nz (List.length_eq_zero_iff.mp pm.length_eq.symm)
  have covers (v) : v∈O ↔ ∃x∈L,g.block x=v := by
    constructor
    · rintro ⟨x,hx,bx⟩
      exact ⟨x,pm.mem_iff.mpr hx,bx⟩
    · rintro ⟨x,hx,bx⟩
      exact ⟨x,pm.mem_iff.mp hx,bx⟩
  change Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O=6 at budget
  have cap : Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+5 := by omega
  obtain ⟨into,_,_⟩ := adverse_weight_budget_general 5 (graph r) g simple (fun _ _=>Iff.rfl) H D center far outer K R
    head last nz nd law span safe bad cap
  have inO (j) : b j∈O := into (inc j)
  have sub : sixSides b ⊆ occupiedEdges g O := by
    intro d hd
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.CycleFlow.side_witness b hd
    exact occupied_edge g (inO j) (inO (j+1)) ⟨port j,src j,dst j⟩
  have avoid : ∀d∈sixSides b,d∉edges (blockTrace g L) := by
    intro d hd used
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.CycleFlow.side_witness b hd
    have cross : s(g.block (port j),g.block (g.mate (port j)))∈edges (blockTrace g L) := by
      rw [src,dst]
      exact used
    have u := (trace_edge_port g simple lL (port j)).mp cross
    have u' : Uses (D.f 4::L) (port j) (g.mate (port j)) := by
      cases L with
      | nil => simp [Uses,edges] at u
      | cons x xs => exact Multiset.mem_add.mpr (Or.inr u)
    have no := congrFun mask j
    simp [sideMask,u'] at no
  have k := sixSides_card b inj
  obtain ⟨q1,q2,q3⟩ := unused_edges_force_spine g simple nonempty nL lL O covers (sixSides b) sub avoid (by omega)

  have adjust := induced_ring_edges g S b inc (fun j=>⟨port j,src j,dst j⟩) pair onto
  rw [←adjust] at q3
  have covered (j) (k : Fin 5) : (b j,k)∈L := by
    apply pm.mem_iff.mpr
    apply (whole _ (inc j)).2 _ rfl
    intro eqv
    exact noHole (eqv ▸ inO j)
  obtain ⟨degs,_⟩ := rank_six_hexagon_degrees (graph r) g simple (fun _ _=>Iff.rfl) H D center far outer
    K R head last nz nd law span safe bad budget.le b inj shield (fun j=>⟨port j,src j,dst j⟩) (fun j _=>pair j) inc (fun j _=>dense _ (inc j))
  have miss (j : Fin 6) (away : j≠0) : ∃u,g.block u=b j ∧ g.mate u∉T := by
    let x : O := ⟨b j,inO j⟩
    have val := degs j x rfl
    rw [if_neg away] at val
    exact degree_four_missing_partner g simple R (D.f 4) x (port j) (src j) val.le
  obtain ⟨_,_,sides,_⟩ := nonsaturated_hexagon_extremes (graph r) g simple (fun _ _=>Iff.rfl) H D
    center far outer K R head last nz nd law span safe bad b inj shield pair port src dst (inc 0) (inc 1) miss
  exact ⟨b,port,L,inj,shield,inc,onto,src,dst,sides,rv,pm,tipV,q1,q2,q3,covered,miss⟩
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.failure_marked_tip_order
