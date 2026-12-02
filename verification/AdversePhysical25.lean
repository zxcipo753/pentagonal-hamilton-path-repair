import RowPrivatePort
import MarkedIngress

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort PentagonFactor.CycleFlow Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

/-- Build the port-labelled 26-cycle, its rows, and its five exterior
port exclusions from one reachable order of the original physical path. -/
theorem failure_physical_twenty_five (r : ZMod p) (ord : orderOf r=5) (away : p ≠ 11)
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
    Nat.card O=25 →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P →
    Nonempty (Physical25 r H D i R) := by
  classical
  intro g P O T S nd law span rank dense count bad
  obtain ⟨b,ports,L,bi,shield,inc,onto,src,dst,side,run,pm,tip,trace,cover,used,full,miss⟩ :=
    failure_marked_tip_order r ord away H D center far outer K R head last nz nd law span rank dense bad
  let c (j : Fin 6) := (ports j).2
  have ring (j) : cross r (b j) (c j)=b (j+1) := by
    rw [←src j]
    exact dst j
  have sides : (c 0=(H.f 1).2 ∧ c 5=(H.f 4).2) ∨ (c 0=(H.f 4).2 ∧ c 5=(H.f 1).2) := by
    rcases side with ⟨a,z⟩|⟨a,z⟩
    · exact .inl ⟨congrArg Prod.snd a,by have hz := congrArg (fun x : Vertex p=>x.2) z; exact hz⟩
    · exact .inr ⟨congrArg Prod.snd a,by have hz := congrArg (fun x : Vertex p=>x.2) z; exact hz⟩
  let q:=blockTrace g L
  have loc (x) : x∈q ↔ x∈O := by rw [←List.mem_toFinset,cover,Set.mem_toFinset]
  have qlen : q.length=25 := by
    rw [←List.toFinset_card_of_nodup trace,cover]
    exact (Set.ncard_eq_toFinset_card' O).symm.trans count
  have same2 := (CubicTrap.PentagonFactor.rim_blocks g D 2).trans (CubicTrap.PentagonFactor.rim_blocks g D 4).symm
  have same3 := (CubicTrap.PentagonFactor.rim_blocks g D 3).trans (CubicTrap.PentagonFactor.rim_blocks g D 4).symm
  have rootOut : (D.f 4).1∉O := by
    rintro ⟨u,mem,atD⟩
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g D (atD.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
    have form : (K++[D.f 2,D.f 3,D.f 4])++R=P := by simp [P]
    apply (List.nodup_append.mp (form.symm ▸ nd)).2.2 _ mem
    have zero := List.mem_of_mem_head? (Option.mem_def.mpr head)
    have one := List.mem_of_getLast? last
    fin_cases j <;> simp [zero,one]
  have notnil : L≠[] := fun empt=>nz ((empt ▸ pm : [].Perm R).nil_eq).symm
  have endL : L.getLast?=some (H.f i) := by cases L with
    | nil => exact (notnil rfl).elim
    | cons _ _ => exact tip
  have prep := (rooted_prefix (K++[D.f 2,D.f 3]) run.ordinary).reach
  have joined : Reach (adj r) P (K++D.f 2::D.f 3::D.f 4::L) := by simpa [T,P] using prep
  have leg := (List.chain'_append.mp (reach_path g.symm law joined)).2.1
  have noD : (D.f 4).1∉q := fun hm=>rootOut ((loc _).mp hm)
  have ndTail := (List.nodup_append.mp nd).2.1
  have ndR : R.Nodup := ndTail.tail.tail.tail
  obtain ⟨M⟩ := build_tail_rows r D L (H.f i) outer endL leg (pm.nodup_iff.mpr ndR) trace qlen noD same2 same3
  have endSite : M.v 25=b 0 := M.last.trans shield.symm
  have memO (j) : b j∈O := ⟨(b j,0),pm.mem_iff.mp (full j 0),rfl⟩
  have n0 (t j) (h : M.v t=b j) : t≠0 := by
    rintro rfl
    exact rootOut ((M.first.symm.trans h).symm ▸ memO j)
  have off (t j k) (a : M.v t=b j) (z : M.v (t+1)=b k) : False := by
    have lo:=n0 t j a
    have hi : t≠25 := by rintro rfl; exact n0 0 k z rfl
    have edge:=M.internal t lo hi
    have haveEdge : s(M.v t,M.v (t+1))∈occupiedEdges g O \ occupiedEdges g S := by
      rw [←used]
      exact Multiset.mem_toFinset.mpr edge
    have good : g.quotientGraph.Adj (M.v t) (M.v (t+1)) := ⟨(M.v t,M.d t),rfl,M.step t⟩
    exact (Finset.mem_sdiff.mp haveEdge).2 (occupied_edge g (a ▸ inc j) (z ▸ inc k) good)
  have all (t : Fin 26) (hit : M.v t∈Set.range b) :
      (M.d t=M.d (t-1)+1 ∨ M.d (t-1)=M.d t+1) ∧ M.Y t=(List.finRange 5).map
        (fun k=>(M.v t,M.d (t-1)+k*(M.d (t-1)-M.d t))) := by
    obtain ⟨j,hj⟩ := hit
    exact M.order t (n0 _ _ hj.symm) (hj ▸ full j)
  have incol := marked_ingress_colour r H far b c ring M.v M.d M.step off endSite sides M.colour
    (by rcases (all 25 ⟨0,endSite.symm⟩).1 with h|h <;> first | exact Or.inl h | exact Or.inr h)
  exact ⟨⟨b,c,M.v,M.d,M.Y,bi,M.vi,shield,endSite,ring,M.step,off,
    fun j=>M.onto _ ((loc _).mpr (memO j)),sides,incol,M.colour,
    fun t hit=>(all t hit).1,fun t hit=>(all t hit).2,M.read.symm ▸ run,
    row_private_port r D M pm b c bi ring off full endSite n0 miss⟩⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.failure_physical_twenty_five
