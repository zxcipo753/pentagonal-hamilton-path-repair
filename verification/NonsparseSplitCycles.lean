import NonsparseSpineRepair
import HoleBlockInPrefix

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Failure gives a reachable physical order with a closable prefix
and a closable suffix. The suffix ends at the actual marked vertex,
and the prefix contains every surviving vertex of the hole pentagon. -/
theorem nonsparse_split_cycles (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    ∃L, ShieldRoot g (H.f i) T (D.f 4::L) ∧ L.Perm R ∧
      (D.f 4::L).getLast?=some (H.f i) ∧
      Reach (adj r) P (K++D.f 2::D.f 3::D.f 4::L) ∧
      (graph r).Adj (D.f 1) (D.f 0) ∧ (graph r).Adj (H.f i) (D.f 2) ∧
      (∀u,g.block u=g.block h → u≠h → u∈K) := by
  classical
  intro g P O T S nd law span rank dense bad
  obtain ⟨budget,b,inj,shield,inc,along,pair,_⟩ := nonsparse_failure_hexagon r ord away H D center far outer K R
    head last nz nd law span rank dense bad
  choose port src dst using along
  have safe := adverse_segment_shield r D (H.f i) outer K R last nd
  have simple := simple_ports r ord
  obtain ⟨_,pref⟩ := equality_hole_block_prefix (graph r) g simple (fun _ _=>Iff.rfl) H D center far outer K R
    head last nz nd law span safe bad budget.le b inj shield (fun j=>⟨port j,src j,dst j⟩) (fun j _=>pair j) inc (fun j _=>dense _ (inc j))
  obtain ⟨Q,⟨run,z,tip,bz⟩,_,_⟩ := rank_six_consecutive_rims (graph r) g simple (fun _ _=>Iff.rfl) H D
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
  obtain ⟨V,rv,_,tipV⟩ := (shield_arrival_signature g H far nt tl (show T.head?=some (D.f 4) from rfl)
    off full hole absent stuck run (zt.symm ▸ tip)).2.2.1
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp (show V.head?=some (D.f 4) from rv.ordinary.head)
  obtain ⟨_,prf⟩ := D.adj 1 (D.f 0)
  have join := (rooted_prefix (K++[D.f 2,D.f 3]) rv.ordinary).reach
  exact ⟨L,rv,(reach_perm rv.ordinary.reach).cons_inv,tipV,by simpa [P,T] using join,
    prf (.inl rfl), (g.adj _ _).mpr (.inl outer.symm),fun u hu live=>(pref u hu).2 live⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.nonsparse_split_cycles
