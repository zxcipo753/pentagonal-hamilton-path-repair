import SevenLeafGeometry
import SevenLeafTurns
import SevenArcBudget
import LeafShieldGain
import PhysicalCycleBalance

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
open private segment_edge_absent from UnattainedShield
variable {p : ℕ} [Fact p.Prime]

/-- If an adverse order of strict-tail rank at most six fails to repair,
its attained set has exactly six blocks and contains the protected block. -/
theorem rank_six_failure_six_attained (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    S.ncard=6 ∧ g.block (H.f i)∈S := by
  classical
  intro g P O T S nd law span rank bad
  have shield : g.block (H.f i)∈S := Classical.byContradiction (fun miss=>bad
    (rank_six_unattained_shield_repairs r ord away H D center far outer K R head last nz nd law span rank miss))
  refine ⟨?_,shield⟩
  have ub := rank_six_at_most_seven_all_primes r ord away H D center far outer K R head last nz nd law span rank bad
  change S.ncard≤7 at ub
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  have lb := (prime_adverse_rank_obstruction r ord H D center far outer K R head last nz nd law span safe bad).1
  change g.quotientGraph.girth≤S.ncard at lb
  have floor : 6≤g.quotientGraph.girth := by simpa [g,away] using contact_quotient_girth_floor r ord
  apply Classical.byContradiction
  intro failed
  have seven : S.ncard=7 := by omega
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord) (fun _ _=>Iff.rfl)
    H D center far outer K R head last nz nd law span safe bad
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : g.mate (H.f i)∉T := by
    change mate r (H.f i)∉T
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have noHole : h∉T := fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  have root : T.head?=some (D.f 4) := rfl
  obtain ⟨b,inj,inc,ordinary,ring,pair,branch,_,notSparse⟩ :=
    seven_attained_geometry r ord away nt tl long absent stuck root seven
  let F := g.block (H.f i)
  have ecap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O+5 := by omega
  obtain ⟨inside,W,budget,deg,one,two⟩ := adverse_weight_budget_general 5 (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad ecap
  let w (j : Fin 6) := W (b j)
  have maxW : (∑j,w j)+W F≤11 := by
    let V := Finset.univ.image b
    have absentF : F∉V := by rintro mem; obtain ⟨j,_,eqv⟩ := Finset.mem_image.mp mem; exact ordinary j eqv
    have tot := budget (insert F V)
    rw [Finset.sum_insert absentF, Finset.sum_image (fun x _ y _ h=>inj h)] at tot
    simpa only [w,Nat.add_comm] using tot
  have sat3 (j : Fin 6) (sat : ∀v,g.block v=b j → g.mate v∈T) : 3≤w j := by
    obtain ⟨_,z,_,_,atZ⟩ := inc j
    let B := frameRim g z
    let v : O := ⟨b j,inside (inc j)⟩
    have atB : g.block (B.f 0)=v.val := by simpa [B,v,frameRim,CubicTrap.PentEscape.listing] using atZ
    have cnt := CubicTrap.PentagonFactor.ShieldPort.resident_degree g (simple_ports r ord) R (D.f 4) v B atB
      Finset.univ (fun k _=>sat _ ((CubicTrap.PentagonFactor.rim_blocks g B k).trans atB))
    have bound := cnt.trans_eq (deg v).symm
    change (Finset.univ : Finset (Fin 5)).card ≤ w j + 2 at bound
    have five : (Finset.univ : Finset (Fin 5)).card=5 := by decide
    omega
  have rootOff (j) : g.block (D.f 4)≠b j := fun eqv=>(whole _ (inc j)).1 (eqv.symm.trans
    (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have covered (j) (v) (same : g.block v=b j) (good : v≠h) : v∈T :=
    List.mem_cons_of_mem _ ((whole _ (inc j)).2 v same good)
  choose port src dst using ring
  let At := MaskAt (n:=3) g (H.f i) T b port
  have turns := leaf_physical_toggle_steps g (simple_ports r ord) nt tl long absent stuck root b inj ordinary
    pair port src dst
  have step : ∀j x,At j x → j≠0 → At (j+1) (PentagonFactor.CycleFlow.flip x j) ∧ At (j-1) (PentagonFactor.CycleFlow.flip x (j-1)) :=
    fun j x live off=>⟨(turns j x live off).1, (turns j x live off).2.1⟩
  have tiny (j) (x) (arr : At j x) (off : j≠0) (cheap : w j≤1) : x j=false ∧ x (j-1)=false := by
    apply (turns j x arr off).2.2
    apply Classical.byContradiction
    intro dense
    have paid : 2≤w j := two _ (inc j) (ordinary j) dense
    omega
  have peak (j) (x) (arr : At j x) (off : j≠0) (right : x j=true) (left : x (j-1)=true) : 3≤w j := by
    apply sat3
    intro v here
    apply Classical.byContradiction
    intro outside
    have missing := nonsaturation_misses_side (n:=3) g (simple_ports r ord) nt tl root absent stuck b port src dst
      (ordinary j) (rootOff j) noHole (covered j) (pair j off) arr ⟨v,here,outside⟩
    simp [right,left] at missing
  have maskNear {j : Fin 6} {x : Mask 3} (near : j=1 ∨ j=5) (reached : At j x) :=
    six_arc_budget At w (W F) maxW (two _ (inc 0) (ordinary 0) notSparse) step
      (fun j _=>one _ (inc j) (ordinary j)) tiny peak near reached
  obtain ⟨I,zI,ri,ti,bi⟩ := inc 1
  have arr1 : At 1 (sideMask (n:=3) g port I) := ⟨I,⟨ri,zI,ti,bi⟩,rfl⟩
  obtain ⟨weightU,weightF,_⟩ := maskNear (Or.inl rfl) arr1
  have missingU : ∃v,g.block v=b 0 ∧ g.mate v∉T := by
    by_contra! all5
    have excess := sat3 0 all5
    omega
  obtain ⟨Q,z,run,tip,loc⟩ := inc 0
  obtain ⟨U,u,gain⟩ := ordinary_nonsaturated_gain g nt tl absent stuck root run tip
    (fun eqv=>rootOff 0 (eqv.trans loc)) (fun eqv=>ordinary 0 (loc.symm.trans eqv)) noHole
    (fun v same=>covered 0 v (same.trans loc)) (loc.symm ▸ missingU)
  have shieldGain := leaf_gain_targets_shield g (simple_ports r ord) tl absent run tip gain b port src dst loc branch
    (fun x arr=>(maskNear (Or.inl rfl) arr).2.2.1) (fun x arr=>(maskNear (Or.inr rfl) arr).2.2.2)
  have row (j) := CubicTrap.PentagonFactor.rim_blocks g H j
  have diff : g.block (H.f 0)≠g.block (D.f 4) := fun eqv=>(whole _ shield).1
    (((row i).trans eqv).trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have full (j : Fin 5) : H.f j∈T := by
    apply List.mem_cons_of_mem
    apply (whole _ shield).2 _ ((row j).trans (row i).symm)
    intro eqv
    exact g.outside (H.f 0) ((congrArg g.block center).trans ((congrArg g.block eqv.symm).trans (row j)))
  have noZero : g.mate (H.f 0)∉T := by change mate r _∉T; rwa [center]
  let fBlock : O := ⟨F,inside shield⟩
  have heavy := gain_into_shield_positive_weight g (simple_ports r ord) H far nt tl diff full noZero absent
    stuck run tip gain (shieldGain.trans (row i)) W fBlock (row i).symm (deg fBlock)
  change 1≤W F at heavy
  omega

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_failure_six_attained
