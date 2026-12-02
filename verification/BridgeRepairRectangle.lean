import AdverseExchange
import CrossedTerminalExchange
import FrontCloseBound

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.Alternating.join_edges from ExchangeAfter
open private CubicTrap.PentagonFactor.PortApproach.pivot_front
  CubicTrap.PentagonFactor.PortApproach.pivot_tail from CrossedTerminalExchange
variable {α : Type} {e : α → α → Bool}

/-- With a fixed bridge cd the two cycle cuts can be toggled independently
by rotating around c on the left and around d on the right. -/
theorem bridge_neighbour_rectangle (S T : List α) (c d a l u v : α)
    (shead : S.head?=some a) (slast : S.getLast?=some l) (aedge : e a c=true)
    (thead : T.head?=some v) (tlast : T.getLast?=some u) (uedge : e u d=true)
    {x y : α} (left : x=a ∨ x=l) (right : y=u ∨ y=v) :
    ∃V, Reach e (S++c::d::T) V ∧ V.head?=some x ∧ V.getLast?=some y := by
  have one : ∃B, Reach e (S++c::d::T) (B++c::d::T) ∧ B.head?=some x := by
    rcases left with eqx|eqx <;> subst x
    · exact ⟨S,.start,shead⟩
    · exact ⟨S.reverse,(CubicTrap.PentagonFactor.PortApproach.pivot_front S (d::T) c a l shead slast aedge).reach,
        by simpa only [List.head?_reverse] using slast⟩
  obtain ⟨B,pre,hd⟩ := one
  rcases right with eqy|eqy <;> subst y
  · exact ⟨_,pre,by simp [List.head?_append,hd],
      by simp [List.getLast?_append,List.getLast?_cons,tlast]⟩
  · have more:=CubicTrap.PentagonFactor.PortApproach.pivot_tail (B++[c]) T d u v tlast thead uedge
    have run : Reach e (B++c::d::T) (B++c::d::T.reverse) := by simpa using more.reach
    exact ⟨_,tailReach pre run,by simp [List.head?_append,hd],
      by simp [List.getLast?_append,List.getLast?_cons,List.getLast?_reverse,thead]⟩

/-- Reroute a path covering two disjoint cycles. Its initial order runs
along the first cycle from c to a, crosses ab, then runs from b to z
along the second cycle. The edge ac closes the first cycle, and zb closes
the second. For any new bridge cd, the cut in the first cycle can stay
in place. Deleting ab and the edge preceding d suffices. A subsequent
endpoint rotation can expose either cycle neighbour of c or of d. If two
chosen neighbours are adjacent, closing the punctured path permits any
neighbour of the omitted vertex to become an endpoint. -/
theorem adjacent_bridge_rectangle_relocation (G : SimpleGraph α) (h : α)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) {P : List α}
    (nd : P.Nodup) (span : ∀v,v∈P ↔ v≠h) (law : EdgeChain e P)
    (A U V : List α) (a b c d l u v z : α)
    (pre : Reach e P ((c::l::A)++(U++d::V)))
    (lastL : (c::l::A).getLast?=some a)
    (startU : U.head?=some b) (endU : U.getLast?=some u)
    (endD : (d::V).getLast?=some z) (nextD : (V++U).head?=some v)
    (leftCycle : e a c=true) (rightCycle : e z b=true) (bridge : e c d=true)
    (x y : α) (left : x=a ∨ x=l) (right : y=u ∨ y=v)
    (contact : e x h=true ∨ e y h=true ∨ (e x y=true ∧ ∃ w, w≠h ∧ e w h=true)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  let L := c::l::A
  let D := d::V
  let W := V++U
  let Q := L.reverse++(D++U)
  have symm : ∀x y,e x y=true → e y x=true := fun x y E=>(rep y x).mpr ((rep x y).mp E).symm
  have path : EdgeChain e (L++(U++D)) := reach_path symm law pre
  have cut := List.chain'_append.mp path
  have split := List.chain'_append.mp cut.2.1
  have hor : e u d=true := split.2.2 u (by simp [endU]) d (by simp [D])
  have dz : D.getLast?=some z := endD
  have lc : L.head?=some c := rfl
  have dc : D.head?=some d := rfl
  have LR : L.reverse.getLast?=some c := by simpa only [List.getLast?_reverse] using lc
  have ar : L.reverse.head?=some a := by simpa only [List.head?_reverse] using lastL
  have ur : (U++D).head?=some b := by simp [List.head?_append,startU]
  have dr : (D++U).head?=some d := by simp [List.head?_append,dc]
  have uw : W.getLast?=some u := by simp [W,List.getLast?_append,endU]
  have lrev : EdgeChain e L.reverse := List.chain'_reverse.mpr (cut.1.imp (fun x y E=>symm x y E))
  have cycled : EdgeChain e (D++U) := by
    apply List.chain'_append.mpr
    exact ⟨split.2.1,split.1,by simpa [dz,startU] using rightCycle⟩
  have qlaw : EdgeChain e Q := by
    apply List.chain'_append.mpr
    exact ⟨lrev,cycled,by simpa [LR,dr] using bridge⟩
  have before := CubicTrap.Alternating.join_edges lastL ur
  have middle := CubicTrap.Alternating.join_edges endU dc
  have after := CubicTrap.Alternating.join_edges LR dr
  have closes := CubicTrap.Alternating.join_edges endD startU
  have budget : AtMost 2 (L++(U++D)) Q := by
    refine ⟨edges L+edges U+edges D,{s(a,b)}+{s(u,d)},{s(c,d)}+{s(z,b)},?_,?_,by simp,by simp⟩
    · rw [before,middle]
      simp only [L,D,add_comm,add_left_comm,add_assoc]
    · change edges (L.reverse++(D++U))=_
      rw [after,closes,reverse_edges]
      simp only [L,D,add_comm,add_left_comm,add_assoc]
  have perm : (L++(U++D)).Perm Q := (List.reverse_perm L).symm.append List.perm_append_comm
  apply TwoExchangeExposure.full G h rep nd span
  refine ⟨_,Q,pre,perm,budget,qlaw,?_⟩
  let S := (l::A).reverse
  have form : S++c::d::W=Q := by simp [Q,L,S,D,W,List.reverse_cons,List.append_assoc]
  have ta : S.head?=some a := by simpa only [S,List.head?_reverse,List.getLast?_cons_cons] using lastL
  have tl : S.getLast?=some l := by simp [S]
  obtain ⟨M,run,hd,last⟩ := bridge_neighbour_rectangle S W c d a l u v ta tl leftCycle nextD uw hor left right
  rw [form] at run
  rcases contact with win|win|⟨cross,w,away,touch⟩
  · exact ⟨M,x,run,.inl hd,win⟩
  · exact ⟨M,y,run,.inr last,win⟩
  · have member : w∈M := ((reach_perm pre).symm.trans (perm.trans (reach_perm run).symm)).mem_iff.mp ((span w).mpr away)
    obtain ⟨N,_,_,reach,tip⟩ := closed_expose_bounded (reach_path symm qlaw run) hd last (symm _ _ cross) member
    exact ⟨N,w,tailReach run reach.reach,tip,touch⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.bridge_neighbour_rectangle
#print axioms CubicTrap.PentagonFactor.adjacent_bridge_rectangle_relocation
