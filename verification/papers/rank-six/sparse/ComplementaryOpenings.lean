import SixResidual
import UniformHexagonMasks

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange
  Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CycleFlow.swept
  CubicTrap.PentagonFactor.CycleFlow.swept_reached from CycleSignBalance
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.CycleFlow.changed_shield_port from UniformHexagonMasks
open private CubicTrap.PentagonFactor.CycleFlow.bit_used from SparseShieldCycle
open private segment_edge_absent from UnattainedShield
open scoped Classical

private theorem complementary_arcs (At : Fin 6 → Mask 3 → Prop)
    (step : ∀j x, At j x → j≠0 →
      At (j+1) (CubicTrap.PentagonFactor.CycleFlow.flip x j) ∧ At (j-1) (CubicTrap.PentagonFactor.CycleFlow.flip x (j-1)))
    (start : ∃x, At 1 x)
    (comparable : ∀u v, At 0 u → At 0 v →
      ((u 0=true → v 0=true) ∧ (u 5=true → v 5=true)) ∨
      ((v 0=true → u 0=true) ∧ (v 5=true → u 5=true))) :
    ∃lo hi, At 0 lo ∧ At 0 hi ∧ (∀j, hi j = !lo j) ∧ lo 0=false ∧ lo 5=false := by
  obtain ⟨x,hx⟩ := start
  have reached := CubicTrap.PentagonFactor.CycleFlow.swept_reached At
    (fun j m hm off=>(step j m hm off).1) x hx
  have left := (step 1 x hx (by decide)).2
  have right := (step 5 _ (reached 5 (by decide)) (by decide)).1
  let a := CubicTrap.PentagonFactor.CycleFlow.flip x 0
  let b := CubicTrap.PentagonFactor.CycleFlow.flip (CubicTrap.PentagonFactor.CycleFlow.swept x 5) 5
  have ha : At 0 a := left
  have hb : At 0 b := right
  have table : ∀ y : Mask 3,
    let l := CubicTrap.PentagonFactor.CycleFlow.flip y 0
    let r := CubicTrap.PentagonFactor.CycleFlow.flip (CubicTrap.PentagonFactor.CycleFlow.swept y 5) 5
    (∀j, r j = !l j) ∧ (∀j, l j = !r j) := by decide +kernel
  obtain ⟨c,d⟩ := table x
  change (∀j, b j = !a j) at c
  change (∀j, a j = !b j) at d
  have zero {v w : Bool} (h : v=true → w=true) (neg : w = !v) : v=false := by
    cases v <;> simp_all
  rcases comparable a b ha hb with h|h
  · exact ⟨a,b,ha,hb,c,zero h.1 (c 0),zero h.2 (c 5)⟩
  · exact ⟨b,a,hb,ha,d,zero h.1 (d 0),zero h.2 (d 5)⟩

variable {p : ℕ} [Fact p.Prime]

/-- From the original Haar path, two actual protected rotation orders end
at the same shield port. Their entire hexagon masks are complements. The
first order omits both shield sides. Both extend to rotations of the whole
punctured path with its prefix unchanged. Sparse attained blocks are allowed. -/
theorem rank_six_complementary_openings (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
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
    ∃(b : Fin 6 → Block p) (port : Fin 6 → Vertex p) (L M : List (Vertex p)),
      Function.Injective b ∧ b 0=g.block (H.f i) ∧ (∀j,b j∈S) ∧
      (∀x∈S,∃j,b j=x) ∧
      (∀j,g.block (port j)=b j ∧ g.block (g.mate (port j))=b (j+1)) ∧
      ((port 0=H.f 1 ∧ g.mate (port 5)=H.f 4) ∨
       (port 0=H.f 4 ∧ g.mate (port 5)=H.f 1)) ∧
      (graph r).Adj (D.f 1) (D.f 0) ∧ (graph r).Adj (H.f i) (D.f 2) ∧
      ShieldRoot g (H.f i) T L ∧ ShieldRoot g (H.f i) T M ∧
      L.getLast?=some (H.f i) ∧ M.getLast?=some (H.f i) ∧
      Reach (adj r) P ((K++[D.f 2,D.f 3])++L) ∧
      Reach (adj r) P ((K++[D.f 2,D.f 3])++M) ∧
      (∀j,sideMask g port M j = !(sideMask g port L j)) ∧
      sideMask g port L 0=false ∧ sideMask g port L 5=false := by
  classical
  intro g P O T S nd law span rank bad
  obtain ⟨b,inj,shield,inc,along,pair,cover,_⟩ :=
    rank_six_failure_residual_hexagon r ord away H D center far outer K R
      head last nz nd law span rank bad
  choose port src dst using along
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core (graph r) g (simple_ports r ord)
    (fun _ _=>Iff.rfl) H D center far outer K R head last nz nd law span safe bad
  have F : g.block (H.f i)∈S := shield ▸ inc 0
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have nt := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : g.mate (H.f i)∉T := by
    change mate r (H.f i)∉T
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have row (j : Fin 5) := CubicTrap.PentagonFactor.rim_blocks g H j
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
    exact fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  let At := MaskAt g (H.f i) T b port
  obtain ⟨Q,z,run,tip,loc⟩ := inc 1
  have hx : At 1 (sideMask g port Q) := ⟨Q,⟨run,z,tip,loc⟩,rfl⟩
  have turns := physical_toggle_steps g (simple_ports r ord) nt tl long absent stuck
    (show T.head?=some (D.f 4) from rfl) b inj shield.symm
    (fun j _ {_} mem=>pair j _ mem) port src dst
  have atF := shield.trans (row i)
  obtain ⟨lo,hi,hlo,hhi,complement,h0,h5⟩ := complementary_arcs At
    (fun j x atX away=>⟨(turns j x atX away).1,(turns j x atX away).2.1⟩) ⟨_,hx⟩
    (comparable_side_masks g H far nt tl (show T.head?=some (D.f 4) from rfl) off full hole absent
      stuck b port atF (src 0) (dst 5))
  have close (mask : Mask 3) (arr : At 0 mask) : ∃V, ShieldRoot g (H.f i) T V ∧
      V.getLast?=some (H.f i) ∧ sideMask g port V=mask := by
    obtain ⟨U,⟨ru,zU,tU,bU⟩,mu⟩ := arr
    obtain ⟨t,et⟩ := CubicTrap.PentagonFactor.rim_surject g H (bU.trans atF)
    obtain ⟨V,rv,quiet,endV⟩ := (shield_arrival_signature g H far nt tl
      (show T.head?=some (D.f 4) from rfl) off full hole absent stuck ru (et.symm ▸ tU)).2.2.1
    refine ⟨V,rv,endV,?_⟩
    rw [←mu]
    funext j
    have keep : Uses V (port j) (g.mate (port j)) ↔ Uses U (port j) (g.mate (port j)) := by
      rw [←CubicTrap.PentagonFactor.mark_mem g V,←CubicTrap.PentagonFactor.mark_mem g U,quiet.signature]
    simp [sideMask,keep]
  obtain ⟨L,lrun,lend,lmask⟩ := close lo hlo
  obtain ⟨M,mrun,mend,mmask⟩ := close hi hhi
  have low (j : Fin 6) (w : lo j=false) : ¬Uses L (port j) (g.mate (port j)) := by
    intro used
    have bit := (CubicTrap.PentagonFactor.CycleFlow.bit_used g port lmask j).mpr used
    rw [w] at bit
    contradiction
  have high (j : Fin 6) (w : lo j=false) : Uses M (port j) (g.mate (port j)) := by
    apply (CubicTrap.PentagonFactor.CycleFlow.bit_used g port mmask j).mp
    rw [complement,w]
    rfl
  have side (x : Vertex p) (bx : g.block x=g.block (H.f 0))
      (u : ¬Uses L x (g.mate x)) (v : Uses M x (g.mate x)) :=
    CubicTrap.PentagonFactor.CycleFlow.changed_shield_port g H far nt tl
      (show T.head?=some (D.f 4) from rfl) off full hole absent stuck
      lrun mrun lend (row i) bx u v
  have leftSide := side (port 0) ((src 0).trans atF) (low 0 h0) (high 0 h0)
  have lastPort : g.block (g.mate (port 5))=b 0 := dst 5
  have rightSide := side (g.mate (port 5)) (lastPort.trans atF)
    (by rw [g.invol]; exact fun u=>low 5 h5 (uses_symm u))
    (by rw [g.invol]; exact uses_symm (high 5 h5))
  have distinct : port 0 ≠ g.mate (port 5) := by
    intro same
    have nb := congrArg (fun v=>g.block (g.mate v)) same
    change g.block (g.mate (port 0))=g.block (g.mate (g.mate (port 5))) at nb
    rw [g.invol,dst,src] at nb
    exact (by decide : (1 : Fin 6)≠5) (inj nb)
  have names : ((port 0=H.f 1 ∧ g.mate (port 5)=H.f 4) ∨
      (port 0=H.f 4 ∧ g.mate (port 5)=H.f 1)) := by
    rcases leftSide with l|l <;> rcases rightSide with s|s
    · exact (distinct (l.trans s.symm)).elim
    · exact Or.inl ⟨l,s⟩
    · exact Or.inr ⟨l,s⟩
    · exact (distinct (l.trans s.symm)).elim
  obtain ⟨_,adjacent⟩ := D.adj 1 (D.f 0)
  refine ⟨b,port,L,M,inj,shield,inc,cover,fun j=>⟨src j,dst j⟩,names,
    adjacent (.inl rfl),(g.adj _ _).mpr (.inl outer.symm),lrun,mrun,lend,mend,
    form ▸ (rooted_prefix (K++[D.f 2,D.f 3]) lrun.ordinary).reach,
    form ▸ (rooted_prefix (K++[D.f 2,D.f 3]) mrun.ordinary).reach,?_,?_,?_⟩
  · simpa [lmask,mmask] using complement
  · simpa [lmask] using h0
  · simpa [lmask] using h5

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_complementary_openings
