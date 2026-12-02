import RankTwoCore

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.ShieldPort.live_in_block from AdverseTailRank
variable {α ι : Type} {e : α → α → Bool}

/-- Cyclically label an attained square with a prescribed initial block. -/
theorem label_four_cycle {V : Type} {G : SimpleGraph V} {j a : V}
    (w : G.Walk j j) (cy : w.IsCycle) (four : w.length=4) (atA : a∈w.support.tail) :
    ∃q : Fin 4 → V, Function.Injective q ∧ q 0=a ∧
      (∀k,G.Adj (q k) (q (k+1))) ∧ (∀v, v∈w.support.tail ↔ ∃k, q k=v) := by
  let v (k : Fin 4) := w.getVert k.val
  have bk : w.getVert 4=w.getVert 0 := by rw [←four,w.getVert_length,w.getVert_zero]
  have inj : Function.Injective v := fun i k eqv => Fin.ext (cy.getVert_injOn'
    (show i.val ≤ w.length-1 by have := i.isLt; omega) (show k.val ≤ w.length-1 by have := k.isLt; omega) eqv)
  have step (k : Fin 4) : G.Adj (v k) (v (k+1)) := by
    have e (k : ℕ) (lt : k<4) := w.adj_getVert_succ (four ▸ lt)
    fin_cases k
    · exact e 0 (by decide)
    · exact e 1 (by decide)
    · exact e 2 (by decide)
    · change G.Adj (w.getVert 3) (w.getVert 0)
      rw [←bk]; exact e 3 (by decide)
  have mem (x : V) : x∈w.support.tail ↔ ∃k, v k=x := by
    constructor
    · intro xm
      obtain ⟨k,kl,ku⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_tail xm)
      have kk : k≤4 := by rw [SimpleGraph.Walk.length_support,four] at kl; omega
      have vu := w.getVert_eq_support_get? (four ▸ kk)
      rw [List.getElem?_eq_getElem kl,ku] at vu
      by_cases hi : k<4
      · exact ⟨⟨k,hi⟩,Option.some.inj vu⟩
      · obtain rfl : k=4 := by omega
        exact ⟨0,bk.symm.trans (Option.some.inj vu)⟩
    · rintro ⟨k,rfl⟩
      rcases (w.mem_support_iff.mp (w.getVert_mem_support k.val)) with eqv|h
      · rw [show v k=j from eqv]
        exact w.end_mem_tail_support cy.not_nil
      · exact h
  obtain ⟨t,et⟩ := (mem a).mp atA
  refine ⟨fun i=>v (t+i),fun i k eqv=>add_left_cancel (inj eqv),by simpa using et,
    fun i=>by simpa [add_assoc] using step (t+i),?_⟩
  intro x
  rw [mem]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k-t,by simp⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,rfl⟩

private theorem no_triangle {V : Type} {G : SimpleGraph V} (girth : 4≤G.girth)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have cy : w.IsCycle := by
    apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    constructor
    · exact .mk' (by simp [SimpleGraph.Walk.support,ab.ne,bc.ne,ca.ne,ab.ne.symm,ca.ne.symm])
    · simp [SimpleGraph.Walk.edges_cons,Sym2.eq_iff,ab.ne,bc.ne,ca.ne,ab.ne.symm,bc.ne.symm,ca.ne.symm]
  have le := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk w cy
  change G.girth≤3 at le
  omega

/-- In a triangle-free quotient, failure with two independent tail cycles
forces precisely four attainable blocks. The shield block is full and its
only resident ports point along the two incident square edges. -/
theorem adverse_square_structure [DecidableEq α] [DecidableEq ι] [Finite ι]
    (G : SimpleGraph α) (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[])
    (girth : 4≤g.quotientGraph.girth) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+1 →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P ∨
      ∃b : Fin 4 → ι, Function.Injective b ∧ b 0=g.block (H.f i) ∧
        (∀j,g.quotientGraph.Adj (b j) (b (j+1))) ∧
        (∀j,¬g.quotientGraph.Adj (b j) (b (j+2))) ∧
        (∀v,v∈shieldBlocks g (H.f i) (D.f 4::R) ↔ ∃j,b j=v) ∧
        (∀x,g.block x=b 0 → x∈R) ∧
        (∀x,g.block x=b 0 → g.mate x∈D.f 4::R →
          g.block (g.mate x)=b 1 ∨ g.block (g.mate x)=b 3) ∧ g.mate (H.f i)∉D.f 4::R := by
  classical
  intro P O nd law span safe budget
  by_cases done : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P
  · exact .inl done
  right
  obtain ⟨j,w,cy,four,attained,a,am,aloc,ane,deg⟩ := (adverse_rank_two_square G g simple rep
    H D center far outer K R head last nz girth nd law span safe budget).resolve_left done
  obtain ⟨q,qi,q0,qs,qmem⟩ := label_four_cycle w cy four am
  let b (k : Fin 4) : ι := (q k).val
  have bi : Function.Injective b := fun _ _ eqv=>qi (Subtype.ext eqv)
  have b0 : b 0=g.block (H.f i) := by simpa only [b,q0] using aloc
  have step (k : Fin 4) : g.quotientGraph.Adj (b k) (b (k+1)) := qs k
  have diagonal (k : Fin 4) : ¬g.quotientGraph.Adj (b k) (b (k+2)) := by
    intro e
    have eqv : k+1+1=k+2 := by ring
    exact no_triangle girth (step k) (eqv ▸ step (k+1)) e.symm
  obtain ⟨_,whole,_,_⟩ := adverse_tail_core G g simple rep
    H D center far outer K R head last nz nd law span safe done
  have val_in (v : ι) (mem : v∈shieldBlocks g (H.f i) (D.f 4::R)) : v∈O := by
    obtain ⟨u,col,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g v h
    exact ⟨u,(whole v mem).2 u col live,col⟩
  have att (v : ι) : v∈shieldBlocks g (H.f i) (D.f 4::R) ↔ ∃k,b k=v := by
    constructor
    · intro mem
      let u : O := ⟨v,val_in v mem⟩
      obtain ⟨k,he⟩ := (qmem u).mp ((attained u).mp mem)
      exact ⟨k,congrArg Subtype.val he⟩
    · rintro ⟨k,rfl⟩
      exact (attained (q k)).mpr ((qmem _).mpr ⟨k,rfl⟩)
  have rowH := CubicTrap.PentagonFactor.rim_blocks g H i
  have hdiff : g.block (H.f i)≠g.block h := by
    intro eqv
    exact g.outside (H.f 0) ((congrArg g.block center).trans (eqv.symm.trans rowH))
  have allH (x : α) (xb : g.block x=b 0) : x∈R :=
    (whole _ ((att _).mpr ⟨0,rfl⟩)).2 x xb (fun ex=>hdiff (b0.symm.trans (xb.symm.trans (congrArg g.block ex))))
  have parts : ((K++[D.f 2,D.f 3,D.f 4])++R)=P := by simp [P]
  have dis := (List.nodup_append.mp (parts.symm ▸ nd)).2.2
  have noD (k : Fin 5) : D.f k∉R := by
    apply dis
    fin_cases k
    · exact List.mem_append_left _ (List.mem_of_mem_head? (Option.mem_def.mpr head))
    · exact List.mem_append_left _ (List.mem_of_getLast? last)
    all_goals simp
  let Y := g.block (g.mate (D.f 4))
  have HY : g.block (H.f i)≠Y := fun eqv => ane (aloc.trans eqv)
  have degree : ((g.quotientGraph.induce O).neighborSet (q 0)).ncard = 2 := by
    rw [q0]
    simpa [am,ane] using deg a
  have se : ((g.quotientGraph.induce O).neighborSet (q 0)) = {q 1,q 3} := by
    apply Set.eq_of_subset_of_ncard_le (s:=({q 1,q 3} : Set O)) ?_ ?_ (Set.toFinite _) |>.symm
    · intro x hx
      rcases hx with h|h
      · exact h ▸ qs 0
      · exact h ▸ (qs 3).symm
    · rw [degree,Set.ncard_pair (fun eqv=>(by decide : (1:Fin 4)≠3) (qi eqv))]
  have dest (x : α) (xb : g.block x=b 0) (xm : g.mate x∈D.f 4::R) :
      g.block (g.mate x)=b 1 ∨ g.block (g.mate x)=b 3 := by
    rcases List.mem_cons.mp xm with y|t
    · have eqv : x=g.mate (D.f 4) := (g.invol x).symm.trans (congrArg g.mate y)
      exact (HY (b0.symm.trans (xb.symm.trans (congrArg g.block eqv)))).elim
    · let v : O := ⟨g.block (g.mate x),g.mate x,t,rfl⟩
      have vv : v∈(g.quotientGraph.induce O).neighborSet (q 0) := ⟨x,xb,rfl⟩
      rw [se] at vv
      exact vv.elim (fun h=>.inl (congrArg Subtype.val h)) (fun h=>.inr (congrArg Subtype.val h))
  refine ⟨b,bi,b0,step,diagonal,att,allH,dest,?_⟩
  rw [outer]
  exact fun h => (List.mem_cons.mp h).elim (fun eqv=>(by decide : (2:Fin 5)≠4) (D.f.injective eqv))
    (noD 2)

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_square_structure
