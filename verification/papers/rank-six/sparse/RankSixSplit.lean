import UnattainedShield
import ShieldArrivalStates

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open scoped Classical
open private CubicTrap.HaarPentagon.segment_edge_absent from UnattainedShield
variable {p : ℕ} [Fact p.Prime]

/-- For reverse-normal paths of strict-tail rank at most six, failure of repair
forces a reachable opening of two disjoint cycles. This applies even with sparse
attained blocks. The original prefix stays fixed throughout the preparation. -/
theorem rank_six_split_or_repair (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O ≤ 6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∃L, ShieldRoot g (H.f i) T (D.f 4::L) ∧ L.Perm R ∧
      (D.f 4::L).getLast?=some (H.f i) ∧
      Reach (adj r) P (K++D.f 2::D.f 3::D.f 4::L) ∧
      (graph r).Adj (D.f 1) (D.f 0) ∧ (graph r).Adj (H.f i) (D.f 2) := by
  classical
  intro g P O T nd law span rank bad
  let S := shieldBlocks g (H.f i) T
  have F : g.block (H.f i) ∈ S := by
    by_contra miss
    exact bad (rank_six_unattained_shield_repairs r ord away H D center far outer K R
      head last nz nd law span rank miss)
  obtain ⟨Q,z,run,tip,bz⟩ := id F
  have safe := CubicTrap.HaarPentagon.segment_edge_absent r D (H.f i) outer K R last nd
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad
  have seq : (K++[D.f 2,D.f 3])++T=P := by simp [T,P]
  have nt := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (seq.symm ▸ law)).2.1
  have row (j) := CubicTrap.PentagonFactor.rim_blocks g H j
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
  obtain ⟨t,zt⟩ := CubicTrap.PentagonFactor.rim_surject g H (bz.trans (row i))
  obtain ⟨V,rv,_,tipV⟩ := (shield_arrival_signature g H far nt tl (show T.head?=some (D.f 4) from rfl)
    off full hole absent stuck run (zt.symm ▸ tip)).2.2.1
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp (show V.head?=some (D.f 4) from rv.ordinary.head)
  obtain ⟨_,prf⟩ := D.adj 1 (D.f 0)
  have join := (rooted_prefix (K++[D.f 2,D.f 3]) rv.ordinary).reach
  exact ⟨L,rv,(reach_perm rv.ordinary.reach).cons_inv,tipV,by simpa [P,T] using join,
    prf (.inl rfl), (g.adj _ _).mpr (.inl outer.symm)⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_split_or_repair
