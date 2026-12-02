import SixResidual
import HexagonDegreeEquality

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange
  Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
open private segment_edge_absent from UnattainedShield
open scoped Classical

private theorem exact_demand {V : Type} [DecidableEq V] (b : Fin 6 → V)
    (inj : Function.Injective b) (W : V → ℕ) (thin sat : Finset (Fin 6))
    (s0 : 0∉thin) (a0 : 0∉sat) (balance : thin.card ≤ sat.card)
    (budget : ∀ C : Finset V, (∑v∈C,W v) ≤ 11)
    (shield : 1 ≤ W (b 0)) (one : ∀j,j≠0 → 1≤W (b j))
    (two : ∀j,j≠0 → j∉thin → 2≤W (b j)) (three : ∀j∈sat,3≤W (b j)) :
    thin.card = sat.card ∧ Disjoint thin sat ∧
    (∀j,W (b j)=if j=0 then 1 else if j∈thin then 1 else if j∈sat then 3 else 2) ∧
    (∀x,(∀j,b j≠x) → W x=0) := by
  classical
  let thick := Finset.univ \ thin
  let charge (j : Fin 6) : ℕ :=
    (if j=0 then 0 else 1)+(if j∈thick then 1 else 0)+(if j∈sat then 1 else 0)
  have mem (j : Fin 6) : j∈thick ↔ j∉thin := by simp [thick]
  have pay (j : Fin 6) : charge j ≤ W (b j) := by
    by_cases atzero : j=0
    · subst j
      simpa [charge,mem,s0,a0] using shield
    · by_cases heavy : j∈sat
      · have enough := three j heavy
        by_cases light : j∈thin <;> simp [charge,mem,atzero,heavy,light] <;> omega
      · by_cases light : j∈thin
        · simpa [charge,mem,atzero,heavy,light] using one j atzero
        · simpa [charge,mem,atzero,heavy,light] using two j atzero light
  have ones : (∑j : Fin 6, if j=0 then 0 else 1 : ℕ) = 5 := by decide
  have ind (T : Finset (Fin 6)) : (∑j : Fin 6, if j∈T then 1 else 0 : ℕ)=T.card := by simp
  have weights : (∑j,charge j) = 5+thick.card+sat.card := by
    simp only [charge,Finset.sum_add_distrib,ones,ind]
  have number : thick.card+thin.card=6 := by
    simpa [thick] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ thin))
  let C := Finset.univ.image b
  have counted : (∑v ∈ C,W v) = ∑j,W (b j) := Finset.sum_image (fun _ _ _ _ h=>inj h)
  have top := budget C
  have low := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun j _=> pay j)
  have tight : (∑j,charge j) = ∑j,W (b j) := by omega
  have point (j) : W (b j)=charge j := ((Finset.sum_eq_sum_iff_of_le
    (fun j _=>pay j)).mp tight j (Finset.mem_univ _)).symm
  have apart : Disjoint thin sat := by
    apply Finset.disjoint_left.mpr
    intro j light heavy
    have nonzero : j≠0 := fun e=>s0 (e ▸ light)
    have cost := three j heavy
    simp [point,charge,mem,nonzero,light,heavy] at cost
  refine ⟨by omega,apart,?_,?_⟩
  · intro j
    rw [point]
    by_cases zero : j=0
    · subst j; simp [charge,mem,s0,a0]
    · by_cases light : j∈thin
      · have missing := Finset.disjoint_left.mp apart light
        simp [charge,mem,zero,light,missing]
      · by_cases heavy : j∈sat <;> simp [charge,mem,zero,light,heavy]
  · intro v out
    have off : v∉C := by simpa [C] using out
    have more := budget (insert v C)
    rw [Finset.sum_insert off] at more
    omega

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 400000 in
/-- Seam-corrected degrees at every occupied block of a hypothetical rank-six
failure. Subtracting two gives the weight. The statement includes sparse
sites, the equality of their number with that of the saturated ordinary
sites, and the corrected degree of every unmarked occupied block. -/
theorem rank_six_failure_exact_degrees (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    let d (v : O) := ((g.quotientGraph.induce O).neighborSet v).ncard+
      (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∃b : Fin 6 → Block p, Function.Injective b ∧ b 0=g.block (H.f i) ∧
      (∀j,b j∈S) ∧ (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧ (∀x∈S,∃j,b j=x) ∧
      let thin := Finset.univ.filter (fun j=>SparseTerminal g (H.f i) T (D.f 4) (b j))
      let sat := Finset.univ.filter (fun j=>j≠0 ∧ ∀v,g.block v=b j → g.mate v∈T)
      thin.card=sat.card ∧ thin.card≤2 ∧ Disjoint thin sat ∧
      (∀j (v : O),v.val=b j → d v=if j=0 then 3 else if j∈thin then 3 else if j∈sat then 5 else 4) ∧
      (∀v : O,(∀j,b j≠v.val) → d v=2) := by
  classical
  intro g P T S O d nd law span rank bad
  obtain ⟨b,inj,shield,inc,along,pair,cover,limit⟩ :=
    rank_six_failure_residual_hexagon r ord away H D center far outer K R
      head last nz nd law span rank bad
  let thin := Finset.univ.filter (fun j=>SparseTerminal g (H.f i) T (D.f 4) (b j))
  let sat := Finset.univ.filter (fun j=>j≠0 ∧ ∀v,g.block v=b j → g.mate v∈T)
  have safe := segment_edge_absent r D (H.f i) outer K R last nd
  have edgeCap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O+5 := by omega
  obtain ⟨loc,W,budget,deg,one,two⟩ := adverse_weight_budget_general 5 (graph r) g
    (simple_ports r ord) (fun _ _=>Iff.rfl) H D center far outer K R head last nz
    nd law span safe bad edgeCap
  obtain ⟨balance,C,three,resident⟩ := cycle_sparse_balance (n:=3) (graph r) g
    (simple_ports r ord) (fun _ _=>Iff.rfl) H D center far outer K R head last nz
    nd law span safe bad b inj shield along (fun j _=>pair j) (inc 0) (inc 1)
  let atBlock (j : Fin 6) : O := ⟨b j,loc (inc j)⟩
  have count (j : Fin 6) (B : Rim (adj r) g.mate) (atB : g.block (B.f 0)=b j)
      (C : Finset (Fin 5)) (res : ∀s∈C,g.mate (B.f s)∈T) : C.card ≤ W (b j)+2 :=
    (CubicTrap.PentagonFactor.ShieldPort.resident_degree g (simple_ports r ord)
      R (D.f 4) (atBlock j) B atB C res).trans_eq (deg (atBlock j)).symm
  have atShield := (CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans shield.symm
  have wc := count 0 H atShield C resident
  have omit0 : 0∉thin := by
    intro mem
    exact (Finset.mem_filter.mp mem).2.choose_spec.2.2.1 shield
  have away0 (j : Fin 6) (ne : j≠0) : b j≠g.block (H.f i) := fun he=>ne (inj (he.trans shield.symm))
  have heavy (j : Fin 6) (mem : j∈sat) : 3≤W (b j) := by
    obtain ⟨_,_,res⟩ := Finset.mem_filter.mp mem
    obtain ⟨_,z,_,_,bz⟩ := inc j
    let B := frameRim g z
    have atB : g.block (B.f 0)=b j := by simpa [B,frameRim,CubicTrap.PentEscape.listing] using bz
    have cost := count j B atB Finset.univ
      (fun s _=>res _ ((CubicTrap.PentagonFactor.rim_blocks g B s).trans atB))
    have five : (Finset.univ : Finset (Fin 5)).card=5 := by decide
    omega
  have avoid0 : 0∉sat := by
    intro mem
    exact (Finset.mem_filter.mp mem).2.1 rfl
  have shieldOne : 1≤W (b 0) := by omega
  have ordinaryOne (j : Fin 6) (ne : j≠0) : 1≤ W (b j) :=
    one _ (inc j) (away0 j ne)
  have ordinaryTwo (j : Fin 6) (ne : j≠0) (nt : j∉thin) : 2≤ W (b j) := by
    apply two _ (inc j) (away0 j ne)
    intro sp
    apply nt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,sp⟩
  have compare {A B : Finset (Fin 6)} (h : A.card≤B.card)
      (ha : ∀j,j∈thin ↔ j∈A) (hb : ∀j,j∈sat ↔ j∈B) : thin.card≤sat.card := by
    rw [Finset.ext ha,Finset.ext hb]
    exact h
  have counts : thin.card≤sat.card := compare balance
    (by intro j; simp only [thin,Finset.mem_filter]; rfl)
    (by intro j; simp only [sat,Finset.mem_filter]; rfl)
  have cap : ∀C : Finset (Block p), (∑v∈C,W v)≤11 := budget
  obtain ⟨equal,disjoint,on,off⟩ := exact_demand b inj W thin sat omit0 avoid0
    counts cap shieldOne ordinaryOne ordinaryTwo heavy
  refine ⟨b,inj,shield,inc,along,cover,equal,limit,disjoint,?_,?_⟩
  · intro j v hv
    have dz : d v=W v.val+2 := (deg v).symm
    rw [dz,hv,on]
    change (if j=0 then 1 else if j∈thin then 1 else if j∈sat then 3 else 2)+2 = _
    split_ifs <;> rfl
  · intro v out
    have dz : d v=W v.val+2 := (deg v).symm
    simp [dz,off _ out]

/-- Coordinate-free form, usable with the port indexing of any other witness. -/
theorem rank_six_degree_at_block (r : ZMod p) (ord : orderOf r=5) (away : p≠11)
    (H D : Rim (adj r) (mate r)) {h : Vertex p} {i : Fin 5} (center : mate r (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : mate r (H.f i)=D.f 2) (K R : List (Vertex p))
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let g := frame r
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    P.Nodup → EdgeChain (adj r) P → (∀v,v∈P ↔ v≠h) →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    ∀ v : O, ((g.quotientGraph.induce O).neighborSet v).ncard+
        (if v.val=g.block (g.mate (D.f 4)) then 1 else 0) =
      if v.val∉S then 2 else if v.val=g.block (H.f i) then 3
      else if SparseTerminal g (H.f i) T (D.f 4) v.val then 3
      else if ∀u,g.block u=v.val → g.mate u∈T then 5 else 4 := by
  classical
  intro g P T S O nd law span rank bad v
  obtain ⟨b,inj,shield,inc,_,cover,_,_,_,on,off⟩ :=
    rank_six_failure_exact_degrees r ord away H D center far outer K R
      head last nz nd law span rank bad
  by_cases present : v.val∈S
  · obtain ⟨j,eqv⟩ := cover _ present
    have coord := on j v eqv.symm
    have atF : j=0 ↔ v.val=g.block (H.f i) :=
      ⟨fun h=>eqv.symm.trans (h ▸ shield),fun h=>inj (eqv.trans (h.trans shield.symm))⟩
    refine coord.trans ?_
    rw [if_neg (not_not_intro present)]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,atF,eqv]
    by_cases isF : v.val=g.block (H.f i)
    · simp [isF]
    · have jn : j≠0 := fun h=>isF (atF.mp h)
      simp only [isF,if_false]
      by_cases sp : SparseTerminal g (H.f i) T (D.f 4) v.val
      · exact (if_pos sp).trans (if_pos sp).symm
      · rw [if_neg sp,if_neg sp]
        by_cases a : ∀u,g.block u=v.val → g.mate u∈T
        · exact (if_pos (And.intro jn a)).trans (if_pos a).symm
        · exact (if_neg (fun h=>a h.2)).trans (if_neg a).symm
  · rw [if_pos present]
    exact off v (fun j eqv=>present (eqv ▸ inc j))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rank_six_failure_exact_degrees
#print axioms CubicTrap.HaarPentagon.rank_six_degree_at_block
