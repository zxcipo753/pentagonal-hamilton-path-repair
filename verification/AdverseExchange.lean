import ArcContacts
import FourNormal
import MateTrappedPrefix

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject CubicTrap.PentagonFactor.head_mem from PuncturedDensity
open private CubicTrap.PentagonFactor.dense_size_plus from PuncturedFull
variable {α ι : Type} {e : α → α → Bool}

/-- A two-edge exchange followed by ordinary endpoint rotation-extension. -/
def TwoExchangeExposure (e : α → α → Bool) (P : List α) (h : α) : Prop :=
  ∃ U V, Reach e P U ∧ U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ RotationExposure e V h

private theorem finish_direct {P Q : List α} {z h : α} (run : Reach e P Q)
    (lg : EdgeChain e Q) (tip : IsEnd Q z) (adj : e z h=true) : TwoExchangeExposure e P h :=
  ⟨Q,Q,run,.refl _,⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩,lg,Q,z,.start,tip,adj⟩

/-- The order of the intact mate arc gives an explicit last rotation. -/
private theorem rotate_far_arc {m : α→α} (B : Rim e m) (T : List α) :
    ∃Q, Rotations e 1 (farArc B ++ B.f 2 :: T) Q ∧ IsEnd Q (B.f 1) := by
  let Q := [B.f 1,B.f 0,B.f 4,B.f 3,B.f 2]++T
  have mv : Q.reverse∈rightMoves e (farArc B ++ B.f 2 :: T).reverse := by
    rw [rightMoves,List.getLast?_reverse]
    change _∈turnsFrom e (B.f 3) _
    apply turnsFrom_iff.mpr
    refine ⟨T.reverse,B.f 2,[B.f 1,B.f 0,B.f 4,B.f 3],by simp [farArc,List.append_assoc],
      (B.adj 3 _).mpr (.inl rfl),by simp [Q,List.append_assoc]⟩
  exact ⟨Q,List.reverse_reverse Q ▸ Rotations.left .start mv,.inl rfl⟩

/-- For the cut at bd in the adverse direction the d-side closes up.
Any way of extending the opposite tail, with port 2 as root, suffices
to complete with at most one two-edge exchange. -/
theorem adverse_tail_growth (g : Frame α ι e) (B : Rim e g.mate) {C F : List α} {h d z : α}
    (far : g.mate (B.f 3)=d) (hole : g.mate (B.f 1)=h)
    (ch : C.head?=some d) (cl : C.getLast?=some z) (closed : e z d=true)
    (fh : F.head?=some (B.f 2)) (size : 2≤F.length)
    (nd : (C.reverse++farArc B++F).Nodup) (lg : EdgeChain e (C.reverse++farArc B++F))
    (sup : ∀v,v∈C.reverse++farArc B++F ↔ v≠h) (grow : CanGrowRight e F) :
    TwoExchangeExposure e (C.reverse++farArc B++F) h := by
  obtain ⟨J,t,v,root,tail,away,atV⟩ := grow
  let K := C.reverse++farArc B
  let pre := (rooted_prefix K root).reach
  have tip : (K++J).getLast?=some t := (List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at tail)).trans tail
  have legal := reach_path g.symm lg pre
  have np := (reach_perm pre).nodup_iff.mpr nd
  have fj := reach_perm root.reach
  have jroot := root.head.trans fh
  have tJ := List.mem_of_getLast? tail
  have tF := fj.mem_iff.mp tJ
  have noK := (List.nodup_append.mp nd).2.2
  have tC : t∉C := fun mem => noK (List.mem_append_left _ (List.mem_reverse.mpr mem)) tF
  have notRim (j : Fin 5) : t≠B.f j := by
    by_cases hit : j=2
    · subst j
      exact (CubicTrap.PentagonFactor.ends_separate (fj.nodup_iff.mpr (List.nodup_append.mp nd).2.1)
        (by rw [fj.length_eq];exact size) jroot tail).symm
    · have mem : B.f j∈farArc B := by
        fin_cases j <;> simp_all only [farArc,List.mem_cons,List.mem_singleton] <;> tauto
      exact fun eqv => noK (List.mem_append_right _ mem) (eqv ▸ tF)
  have touch : e (B.f 1) h=true := (B.adj 1 _).mpr (.inr (.inr hole.symm))
  by_cases hit : v=h
  · exact finish_direct pre legal (.inr tip) (hit ▸ atV)
  by_cases vc : v∈C
  · have bigLeg : EdgeChain e (C.reverse++(farArc B++J)) := by simpa [K,List.append_assoc] using legal
    have bigNd : (C.reverse++(farArc B++J)).Nodup := by simpa [K,List.append_assoc] using np
    have bTail : (farArc B++J).getLast?=some t := (List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at tail)).trans tail
    obtain ⟨T,_,pm,cost,ok⟩ := rehang_cycle g.symm ch cl closed (show (farArc B++J).head?=some (B.f 3) by rfl)
      bTail bigNd bigLeg ⟨v,vc,atV⟩
    have eqP : K++J=C.reverse++(farArc B++J) := List.append_assoc ..
    obtain ⟨L,jdef⟩ := List.head?_eq_some_iff.mp jroot
    have eqQ : (farArc B++J)++T=farArc B++B.f 2::(L++T) := by simp [jdef,List.append_assoc]
    obtain ⟨W,rot,tipw⟩ := rotate_far_arc B (L++T)
    exact ⟨K++J,_,pre,eqP ▸ pm,eqP ▸ cost,ok,W,B.f 1,eqQ ▸ rot.reach,tipw,touch⟩
  have vm := (sup v).mpr hit
  have whereV : v∈farArc B := by simpa [vc,away] using vm
  rcases (show v=B.f 3 ∨ v=B.f 4 ∨ v=B.f 0 ∨ v=B.f 1 by simpa [farArc] using whereV) with q|q|q|q
  · subst v
    rcases (B.adj 3 _).mp (g.symm _ _ atV) with v|v|v
    · exact (notRim _ v).elim
    · exact (notRim _ v).elim
    · exact (tC ((v.trans far).symm ▸ CubicTrap.PentagonFactor.head_mem ch)).elim
  · subst v
    obtain ⟨Q,pm,cost,ql,qe⟩ := arc_at_four B C.reverse J jroot tail legal atV
    exact ⟨K++J,Q,pre,pm,cost,ql,Q,B.f 1,.start,.inr qe,touch⟩
  · subst v
    obtain ⟨Q,turn,qe⟩ := arc_at_zero B C.reverse J tail atV
    have reach := tailReach pre turn.reach
    exact finish_direct reach (reach_path g.symm lg reach) (.inr qe) touch
  · subst v
    rcases (B.adj 1 _).mp (g.symm _ _ atV) with v|v|v
    · exact (notRim _ v).elim
    · exact (notRim _ v).elim
    · exact ((sup t).mp (List.mem_append_right _ tF) (v.trans hole)).elim

/-- A failed full protocol forces a trapped tail with at least four
times the quotient girth plus two vertices. -/
theorem adverse_tail_obstruction [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {C F : List α} {h d z : α}
    (far : g.mate (B.f 3)=d) (hole : g.mate (B.f 1)=h)
    (ch : C.head?=some d) (cl : C.getLast?=some z) (closed : e z d=true)
    (fh : F.head?=some (B.f 2)) (size : 2≤F.length)
    (nd : (C.reverse++farArc B++F).Nodup) (lg : EdgeChain e (C.reverse++farArc B++F))
    (sup : ∀v,v∈C.reverse++farArc B++F ↔ v≠h)
    (fail : ¬TwoExchangeExposure e (C.reverse++farArc B++F) h) :
    ¬CanGrowRight e F ∧
    (∀a∈g.tipBlocks F,a≠g.block (B.f 2) ∧ FourIn g F a) ∧
    (∃ i, ∃ w : (g.quotientGraph.induce (g.tipBlocks F)).Walk i i,w.IsCycle) ∧
    4*Nat.card (g.tipBlocks F)+2≤F.length ∧ 4*g.quotientGraph.girth+2≤F.length := by
  classical
  have stuck := fun can => fail (adverse_tail_growth g B far hole ch cl closed fh size nd lg sup can)
  have nF := (List.nodup_append.mp nd).2.1
  have lF := (List.chain'_append.mp lg).2.1
  have apart (a) (mem : a∈g.tipBlocks F) : a≠g.block (B.f 2) := by
    obtain ⟨Q,w,run,last,rfl⟩ := mem
    intro eqv
    have blk := eqv.trans (CubicTrap.PentagonFactor.rim_blocks g B 2)
    obtain ⟨t,hit⟩ := CubicTrap.PentagonFactor.rim_surject g B blk
    have perm := reach_perm run.reach
    by_cases same : t=2
    · subst t
      exact (CubicTrap.PentagonFactor.ends_separate (perm.nodup_iff.mpr nF)
        (by rw [perm.length_eq];exact size) (run.head.trans fh) last) hit
    · have known : B.f t∈farArc B := by
        fin_cases t <;> simp_all only [farArc,List.mem_cons,List.mem_singleton] <;> tauto
      exact (List.nodup_append.mp nd).2.2 (List.mem_append_right _ known)
        (hit.symm ▸ (perm.mem_iff.mp (List.mem_of_getLast? last)))
  have thick := fun a ha => four_in_trapped_block g fh nF lF stuck ha (apart a ha)
  have full := rooted_full_block g fh nF lF stuck apart
  have count := CubicTrap.PentagonFactor.dense_size_plus g F (B.f 2) (CubicTrap.PentagonFactor.head_mem fh) apart thick full
  obtain ⟨cycles,bound⟩ := (extend_or_quotient_cycle g simple nF lF size).resolve_left stuck
  exact ⟨stuck,fun a mem => ⟨apart a mem,thick a mem⟩,cycles,count,
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 bound) 2).trans count⟩

/-- The ordered edge and rotation witnesses give the original labelled
graph's Hamilton-path repair, with the same budget. -/
theorem TwoExchangeExposure.full (G : SimpleGraph α) (h : α) {P : List α}
    (rep : ∀ x y,e x y=true ↔ G.Adj x y) (nd : P.Nodup) (sup : ∀v,v∈P ↔ v≠h)
    (ok : TwoExchangeExposure e P h) : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨A,T,pre,pm,cost,legal,ex⟩ := ok
  have perm := pm.symm.trans (reach_perm pre)
  have ham := HoleSubdivision.HoleGraph.exposure_hamilton G h rep (perm.nodup_iff.mpr nd)
    legal (fun v => perm.mem_iff.trans (sup v)) ex
  have eqv : HoleSubdivision.HoleGraph.edge G=e := by
    funext x y
    by_cases b : e x y=true
    · simp [HoleSubdivision.HoleGraph.edge,b,(rep ..).mp b]
    · simp [HoleSubdivision.HoleGraph.edge,(rep x y).not.mp b,Bool.eq_false_iff.mpr b]
  exact ⟨A,T,eqv.symm ▸ pre,pm,cost,legal.imp (fun x y ed => (rep x y).mp ed),ham⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.adverse_tail_growth

#print axioms CubicTrap.PentagonFactor.adverse_tail_obstruction
#print axioms CubicTrap.PentagonFactor.TwoExchangeExposure.full
