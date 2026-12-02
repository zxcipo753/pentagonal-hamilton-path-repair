import TricyclicRoutes
import ElevenCoreHole
import RankTwoCore

namespace CubicTrap.PentagonFactor.ShieldPort
open scoped Classical
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.ShieldPort.live_in_block CubicTrap.PentagonFactor.ShieldPort.seam_neighbour from AdverseTailRank
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
variable {α ι : Type} {e : α → α → Bool}

private theorem weighted_sum_general (k : ℕ) {V ι : Type} [DecidableEq V] [Finite V] (G : SimpleGraph V)
    (Y : V) (tag : V ↪ ι) (base : ∀v,2≤(G.neighborSet v).ncard+(if v=Y then 1 else 0))
    (budget : Nat.card G.edgeSet≤Nat.card V+k) :
    ∃W : ι → ℕ, (∀C : Finset ι, ∑ b ∈ C,W b≤2*k+1) ∧
      ∀v,W (tag v)+2=(G.neighborSet v).ncard+(if v=Y then 1 else 0) := by
  classical
  letI := Fintype.ofFinite V
  let w (v : V) := (G.neighborSet v).ncard+(if v=Y then 1 else 0)-2
  have eqw v : w v+2=G.degree v+(if v=Y then 1 else 0) := by
    have d : (G.neighborSet v).ncard=G.degree v := Set.ncard_eq_toFinset_card' _
    have h := base v
    dsimp [w]; omega
  have s : (∑ v : V, (w v+2))=∑ v : V, (G.degree v+(if v=Y then 1 else 0)) := Finset.sum_congr rfl (fun v _=>eqw v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges] at s
  have one : (∑ v : V, if v=Y then 1 else 0 : ℕ)=1 := by simp
  rw [one] at s
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at s
  have bound : G.edgeFinset.card≤Fintype.card V+k := by simpa [Nat.card_eq_fintype_card] using budget
  have small : ∑ v : V,w v≤2*k+1 := by omega
  let W (b : ι) := if h : ∃v,tag v=b then w h.choose else 0
  have same (v : V) : W (tag v)=w v := by
    dsimp [W]; split
    next h => exact congrArg w (tag.injective h.choose_spec)
    next h => exact (h ⟨v,rfl⟩).elim
  refine ⟨W,?_,fun v=>?_⟩
  · intro C
    let U := Finset.univ.map tag
    calc
      ∑ b ∈ C,W b = ∑ b ∈ C ∩ U,W b := (Finset.sum_subset Finset.inter_subset_left (by
        intro b bc out
        have no : ¬∃v,tag v=b := by
          rintro ⟨v,rfl⟩; exact out (Finset.mem_inter.mpr ⟨bc,Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩)
        simp [W,no])).symm
      _ ≤ ∑ b ∈ U,W b := Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = ∑v : V,w v := by simp [U,same]
      _ ≤ 2*k+1 := small
  · rw [same]; exact Nat.sub_add_cancel (base v)

private theorem resident_degree [DecidableEq ι] [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (R : List α) (root : α) (v : tailOccupancy g R) (B : Rim e g.mate) (loc : g.block (B.f 0)=v.val)
    (S : Finset (Fin 5)) (res : ∀i∈S,g.mate (B.f i)∈root::R) :
    S.card≤((g.quotientGraph.induce (tailOccupancy g R)).neighborSet v).ncard+
      (if v.val=g.block (g.mate root) then 1 else 0) := by
  classical
  let O := tailOccupancy g R
  let J := g.quotientGraph.induce O
  let usable := S.filter fun k=>g.mate (B.f k)∈R
  let rest := S \ usable
  have part : usable.card+rest.card=S.card := by
    simpa [rest,Nat.add_comm] using Finset.card_sdiff_add_card_eq_card (show usable⊆S from Finset.filter_subset ..)
  have row (i) : g.block (B.f i)=v.val := (CubicTrap.PentagonFactor.rim_blocks g B i).trans loc
  let target (i : usable) : O := ⟨g.block (g.mate (B.f i.val)),_,(Finset.mem_filter.mp i.property).2,rfl⟩
  have tgtIn (k : usable) : target k∈J.neighborSet v := ⟨B.f k.val,row _,rfl⟩
  have inj : Function.Injective target := by
    intro a b eqv
    exact Subtype.ext (B.f.injective (simple _ _ ((row _).trans (row _).symm) (congrArg Subtype.val eqv)))
  let nb (k : usable) : J.neighborSet v := ⟨_,tgtIn k⟩
  have nIn := Nat.card_le_card_of_injective nb (fun _ _ eqv=>inj (congrArg Subtype.val eqv))
  change Nat.card usable≤Nat.card (J.neighborSet v) at nIn
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at nIn
  have seam (k : Fin 5) (hk : k∈rest) : g.mate (B.f k)=root := by
    obtain ⟨ks,ku⟩ := Finset.mem_sdiff.mp hk
    exact (List.mem_cons.mp (res _ ks)).resolve_right (fun h=>ku (Finset.mem_filter.mpr ⟨ks,h⟩))
  have bound : rest.card≤1 := Finset.card_le_one.mpr (fun a ha b hb=>
    B.f.injective (g.invol.injective ((seam a ha).trans (seam b hb).symm)))
  by_cases eqv : v.val=g.block (g.mate root)
  · rw [if_pos eqv]; change _≤Nat.card (J.neighborSet v)+1; omega
  · have emp : rest=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun k hk=>eqv
      ((row k).symm.trans (congrArg g.block ((g.invol _).symm.trans (congrArg g.mate (seam k hk))))))
    rw [if_neg eqv,Nat.add_zero]; rw [emp,Finset.card_empty] at part
    change _≤Nat.card (J.neighborSet v); omega

/-- A connected strict tail of cycle rank at most k+1 has at most 2k+1
units of degree excess. Each ordinary attained endpoint block spends at least one unit,
and every ordinary nonsparse or punctured endpoint block spends two. -/
theorem adverse_weight_budget_general [DecidableEq α] [DecidableEq ι] [Finite ι] (k : ℕ) (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+k →
      S⊆O ∧ ∃W : ι→ℕ,(∀C : Finset ι, ∑ b ∈ C,W b≤2*k+1) ∧
        (∀v : O,W v.val+2=((g.quotientGraph.induce O).neighborSet v).ncard+
            (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)) ∧
        (∀b∈S,b≠g.block (H.f i) → 1≤W b) ∧
        (∀b∈S,b≠g.block (H.f i) → ¬SparseTerminal g (H.f i) T (D.f 4) b → 2≤W b) := by
  classical
  intro P O T S nd law span safe bad budget
  obtain ⟨stuck,whole,⟨j,c,cy⟩,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe bad
  have inc : S⊆O := by
    intro b hb
    obtain ⟨x,xb,live⟩ := CubicTrap.PentagonFactor.ShieldPort.live_in_block g b h
    exact ⟨x,(whole _ hb).2 _ xb live,xb⟩
  have flex (b : ι) : ∃v∈S,v≠b := by
    letI := Fintype.ofFinite S
    have hi := cy.support_nodup.length_le_card
    have lo := cy.three_le_length
    simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at hi
    change c.length≤Fintype.card S at hi
    haveI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases jb : j.val=b
    · obtain ⟨k,nk⟩ := exists_ne (j : S)
      exact ⟨k.val,k.property,fun h=>nk (Subtype.ext (h.trans jb.symm))⟩
    · exact ⟨j.val,j.property,jb⟩
  let y := R.head nz
  have first : R.head?=some y := List.head?_eq_head nz
  have seam : y=g.mate (D.f 4) := by
    obtain ⟨L,form⟩ := List.head?_eq_some_iff.mp first
    apply CubicTrap.PentagonFactor.ShieldPort.seam_neighbour D head (S:=L)
    · simpa only [P,form] using nd
    · simpa only [P,form] using law
  let Y : O := ⟨g.block y,y,List.mem_of_mem_head? (Option.mem_def.mpr first),rfl⟩
  let J := g.quotientGraph.induce O
  have parts : ((K++[D.f 2,D.f 3,D.f 4])++R)=P := by simp [P]
  have seq : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have dis := (List.nodup_append.mp (parts.symm ▸ nd)).2.2
  have nt := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
  have lt := (List.chain'_append.mp (seq.symm ▸ law)).2.1
  have valY : Y.val=g.block (g.mate (D.f 4)) := congrArg g.block seam
  have base (v : O) : 2≤(J.neighborSet v).ncard+(if v=Y then 1 else 0) := by
    by_cases vy : v=Y
    · obtain ⟨t,ts,ne⟩ := flex v.val
      obtain ⟨x,xin,xb⟩ := inc ts
      obtain ⟨u,m,edge⟩ := occupied_block_neighbour g (List.chain'_append.mp (parts.symm ▸ law)).2.1
        v.property ⟨x,xin,fun h=>ne (xb.symm.trans h)⟩
      have pos := (Set.ncard_pos (J.neighborSet v).toFinite).mpr (show (J.neighborSet v).Nonempty from ⟨⟨u,m⟩,edge⟩)
      rw [if_pos vy]; omega
    · rw [if_neg vy,Nat.add_zero]
      exact movable_end_degree g simple D nt lt (fun m=>dis (by simp : D.f 3∈K++[D.f 2,D.f 3,D.f 4]) m)
        (fun m=>dis (List.mem_append_left _ (List.mem_of_mem_head? (Option.mem_def.mpr head))) m) nz flex v
        (fun h=>vy (Subtype.ext (h.trans valY.symm)))
  obtain ⟨W,total,eqw⟩ := weighted_sum_general k J Y ⟨Subtype.val,Subtype.val_injective⟩ base budget
  have weight (v : O) : W v.val+2=(J.neighborSet v).ncard+(if v.val=g.block (g.mate (D.f 4)) then 1 else 0) := by
    have key : v.val=g.block (g.mate (D.f 4)) ↔ v=Y :=
      ⟨fun h=>Subtype.ext (h.trans valY.symm),fun h=>h ▸ valY⟩
    simpa only [key] using eqw v
  have supply := (adverse_attainable_ports G g simple rep H D center far outer K R head last nz
      nd law span safe).resolve_left bad
  have both (b : ι) (bs : b∈S) (bf : b≠g.block (H.f i)) : 1≤W b ∧
      (¬SparseTerminal g (H.f i) T (D.f 4) b → 2≤W b) := by
    obtain ⟨Q,z,arr,tip,loc⟩ := bs
    let B := frameRim g z
    have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
    have atB : g.block (B.f 0)=b := (congrArg g.block zero).trans loc
    have row (k) : g.block (B.f k)=b := (CubicTrap.PentagonFactor.rim_blocks g B k).trans atB
    have hit : b∈S := ⟨Q,z,arr,tip,loc⟩
    let F := Finset.univ.filter fun k : Fin 5 => g.mate (B.f k)∈T
    have mem (k) : k∈F ↔ g.mate (B.f k)∈T := by simp [F]
    let v : O := ⟨b,inc hit⟩
    have ct : F.card≤W b+2 := (weight v).symm ▸ resident_degree g simple R (D.f 4) v B atB F
      (fun k m=>(mem k).mp m)
    obtain ⟨E,live⟩ := supply b hit bf
    have ip (k : Fin 3) : ∃j,B.f j=E k := CubicTrap.PentagonFactor.rim_surject g B ((live k).1.trans atB.symm)
    let pick (k : Fin 3) : F := ⟨(ip k).choose,(mem _).mpr ((ip k).choose_spec.symm ▸ (live k).2)⟩
    have inject : Function.Injective pick := fun a d eqv=>E.injective ((ip a).choose_spec.symm.trans
      ((congrArg B.f (congrArg Subtype.val eqv)).trans (ip d).choose_spec))
    have low := Fintype.card_le_of_injective pick inject
    simp only [Fintype.card_fin,Fintype.card_coe] at low
    refine ⟨by omega,?_⟩
    intro dense
    apply Nat.le_of_not_gt
    intro cheap
    have few : F.card≤3 := by omega
    have away := (whole _ hit).1
    have rootOff : b≠g.block (D.f 4) := fun h=>away (h.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
    have shieldOff : b≠g.block (g.mate (H.f i)) := fun h=>away
      (h.trans ((congrArg g.block outer).trans (CubicTrap.PentagonFactor.rim_blocks g D 2)))
    by_cases hole : b=g.block h
    · obtain ⟨j,jh⟩ := CubicTrap.PentagonFactor.rim_surject g B (hole.symm.trans atB.symm)
      have all := (adverse_hole_contacts G g simple rep H D center far outer K R head last nz
        nd law span safe bad (hole ▸ hit)).1
      have four : (Finset.univ.erase j).card=4 := by simp
      have sub : Finset.univ.erase j⊆F := by
        intro k km
        exact (mem k).mpr (all _ ((row k).trans hole)
          (fun same=>(Finset.mem_erase.mp km).1 (B.f.injective (same.trans jh.symm))))
      have lower := Finset.card_le_card sub
      omega
    · apply dense
      exact ⟨B,atB,rootOff,bf,shieldOff,fun k=>List.mem_cons_of_mem _ ((whole _ hit).2 _ (row k)
        (fun eqv=>hole ((row k).symm.trans (congrArg g.block eqv)))),F,few,fun k=>(mem k).mpr⟩
  exact ⟨inc,W,total,weight,fun b bs bf=>(both b bs bf).1,fun b bs bf=>(both b bs bf).2⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_weight_budget_general
