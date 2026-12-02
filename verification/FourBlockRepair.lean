import BicyclicTailRepair

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.ShieldPort.no_triangle from RankTwoLabel
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.ShieldPort.live_in_block from AdverseTailRank
variable {α ι : Type} {e : α → α → Bool}

/-- Four attainable blocks containing the shield source force repair if its
occupied quotient degree is at most two. There is no tail cycle-rank bound. -/
theorem adverse_four_blocks_repair [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (girth : 4≤g.quotientGraph.girth) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let S := shieldBlocks g (H.f i) (D.f 4::R)
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    S.ncard=4 → g.block (H.f i)∈S →
    (∀v : O,v.val=g.block (H.f i) → ((g.quotientGraph.induce O).neighborSet v).ncard≤2) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  intro P S O nd law span safe size reached degree
  by_contra bad
  obtain ⟨_,whole,⟨j,w,cy⟩,_⟩ := adverse_tail_core G g simple rep H D center far outer K R
    head last nz nd law span safe bad
  letI := Fintype.ofFinite S
  have cnt : Fintype.card S=4 := by simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card] using size
  let emb : (g.quotientGraph.induce S) ↪g g.quotientGraph := SimpleGraph.Embedding.induce S
  have low := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk (w.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at low
  have hi := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at hi
  change w.length≤Fintype.card S at hi
  have four : w.length=4 := by omega
  have univ : w.support.tail.toFinset=Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup cy.support_nodup,List.length_tail,SimpleGraph.Walk.length_support,
      Nat.add_sub_cancel,four,cnt]
  have all (v : S) : v∈w.support.tail := by
    apply List.mem_toFinset.mp
    change v∈w.support.tail.toFinset
    rw [univ]; exact Finset.mem_univ _
  let a : S := ⟨g.block (H.f i),reached⟩
  obtain ⟨q,qi,q0,qs,qmem⟩ := label_four_cycle w cy four (all a)
  let b (k : Fin 4) : ι := (q k).val
  have bi : Function.Injective b := Subtype.val_injective.comp qi
  have b0 : b 0=g.block (H.f i) := congrArg Subtype.val q0
  have step (k : Fin 4) : g.quotientGraph.Adj (b k) (b (k+1)) := qs k
  have diagonal (k : Fin 4) : ¬g.quotientGraph.Adj (b k) (b (k+2)) := by
    intro d
    have e : g.quotientGraph.Adj (b (k+1)) (b (k+2)) := by simpa [add_assoc] using step (k+1)
    exact CubicTrap.PentagonFactor.ShieldPort.no_triangle girth (step k) e d.symm
  have att (v : ι) : v∈S ↔ ∃k,b k=v := by
    constructor
    · intro hv
      obtain ⟨k,eqv⟩ := (qmem ⟨v,hv⟩).mp (all _)
      exact ⟨k,congrArg Subtype.val eqv⟩
    · rintro ⟨k,rfl⟩; exact (q k).property
  have inO (v) (hv : v∈S) : v∈O := by
    obtain ⟨u,ub,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g v h
    exact ⟨u,(whole v hv).2 _ ub live,ub⟩
  let t (k : Fin 4) : O := ⟨b k,inO _ (q k).property⟩
  have tj : Function.Injective t := fun _ _ same=>bi (congrArg (fun v : O=>v.val) same)
  have N := degree (t 0) b0
  have se : (g.quotientGraph.induce O).neighborSet (t 0)={t 1,t 3} := by
    apply Set.eq_of_subset_of_ncard_le (s:=({t 1,t 3} : Set O)) ?_ ?_ (Set.toFinite _) |>.symm
    · intro x hx
      rcases hx with h'|h'
      · exact h' ▸ step 0
      · exact h' ▸ (step 3).symm
    · rw [Set.ncard_pair (fun eqv=>(by decide : (1:Fin 4)≠3) (tj eqv))]
      exact N
  have Haway : g.block (H.f i)≠g.block h := fun eqv=>g.outside (H.f 0)
    ((congrArg g.block center).trans (eqv.symm.trans (CubicTrap.PentagonFactor.rim_blocks g H i)))
  have allH (x) (xb : g.block x=b 0) : x∈R :=
    (whole _ (q 0).property).2 _ xb (fun eqv=>Haway (b0.symm.trans (xb.symm.trans (congrArg g.block eqv))))
  have hy : g.block (H.f i)≠g.block (g.mate (D.f 4)) := by
    intro same
    have m2 : g.mate (D.f 2)=H.f i := by rw [←outer,g.invol]
    have eqv := simple (D.f 2) (D.f 4)
      ((CubicTrap.PentagonFactor.rim_blocks g D 2).trans (CubicTrap.PentagonFactor.rim_blocks g D 4).symm)
      ((congrArg g.block m2).trans same)
    exact (by decide : (2:Fin 5)≠4) (D.f.injective eqv)
  have ports (x) (xb : g.block x=b 0) (xm : g.mate x∈D.f 4::R) :
      g.block (g.mate x)=b 1 ∨ g.block (g.mate x)=b 3 := by
    rcases List.mem_cons.mp xm with eqv|inR
    · have xt := (g.invol x).symm.trans (congrArg g.mate eqv)
      exact (hy (b0.symm.trans (xb.symm.trans (congrArg g.block xt)))).elim
    · let v : O := ⟨g.block (g.mate x),g.mate x,inR,rfl⟩
      have vnear : v∈(g.quotientGraph.induce O).neighborSet (t 0) := ⟨x,xb,rfl⟩
      rw [se] at vnear
      exact vnear.elim (fun h'=>.inl (congrArg Subtype.val h')) (fun h'=>.inr (congrArg Subtype.val h'))
  have parts : (K++[D.f 2,D.f 3])++D.f 4::R=P := by simp [P]
  have missing : g.mate (H.f i)∉D.f 4::R := fun mem=>(List.nodup_append.mp (parts.symm ▸ nd)).2.2
    (show D.f 2∈K++[D.f 2,D.f 3] by simp) (outer ▸ mem)
  exact bad (adverse_repair_from_square G g simple rep H D center far outer K R head last nz nd law span safe
    ⟨b,bi,b0,step,diagonal,att,allH,ports,missing⟩)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_four_blocks_repair
