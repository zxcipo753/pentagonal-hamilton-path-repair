import OrderCycle
import StrandRoutes
import ProtectedArm

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.PentagonFactor.used_oriented from PentSaturation
open private CubicTrap.PentagonFactor.SaturatedRouting.exit_drop from SaturatedAccess
open private CubicTrap.PentagonFactor.SaturatedRouting.rim_adj
  CubicTrap.PentagonFactor.SaturatedRouting.joinData from SaturatedRouting
open private CubicTrap.PentagonFactor.StrandRoutes.tail_pivot from StrandRoutes
variable {α ι : Type} {e : α → α → Bool}

private theorem dichotomy : ∀ k a b c z : Port, [k,a,b,c,z].Nodup →
    legal k (a,b) (c,z)=true → pairedNeighbours k (a,b) (c,z)=true ∨
      rim z k=true ∨ (rim z b=true ∧ rim c k=true) := by decide

/-- Cut a chosen matching edge in a spanning path closed by a rim edge.
The matching partner becomes an endpoint, with one rim edge inserted. -/
private theorem open_at_match (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    {j z t : Port} (hd : P.head?=some (B.f j)) (last : P.getLast?=some (B.f z))
    (close : rim z j=true) (lg : EdgeChain e P) (used : Uses P (B.f t) (g.mate (B.f t))) :
    ∃Q, P.Perm Q ∧ AtMost 1 P Q ∧ EdgeChain e Q ∧ IsEnd Q (g.mate (B.f t)) ∧
      matchingEdges g.mate P=matchingEdges g.mate Q+{s(B.f t,g.mate (B.f t))} := by
  classical
  have cut {u v : α} (o : ∃ A D : List α,P=A++u::v::D)
      (pick : u=g.mate (B.f t) ∨ v=g.mate (B.f t)) (edge : s(u,v)=s(B.f t,g.mate (B.f t))) : ∃Q, P.Perm Q ∧ AtMost 1 P Q ∧ EdgeChain e Q ∧ IsEnd Q (g.mate (B.f t)) ∧
      matchingEdges g.mate P=matchingEdges g.mate Q+{s(B.f t,g.mate (B.f t))} := by
    obtain ⟨A,D,form⟩ := o
    let L := A++[u]
    let R := v::D
    have p : P=L++R := by simp [form,L,R]
    have ll : L.getLast?=some u := by simp [L]
    have rh : R.head?=some v := rfl
    have lh : L.head?=some (B.f j) := by simpa [p,List.head?_append,L] using hd
    have rl : R.getLast?=some (B.f z) := by simpa [p,List.getLast?_append_of_ne_nil _ (show R≠[] by simp [R])] using last
    have le := List.chain'_append.mp (p ▸ lg)
    have old := PosaExchange.join_edges ll rh
    have new := PosaExchange.join_edges rl lh
    have out : IsEnd (R++L) (g.mate (B.f t)) := by
      rcases pick with h|h
      · exact .inr (by simpa [List.getLast?_append_of_ne_nil _ (show L≠[] by simp [L])] using ll.trans (congrArg some h))
      · exact .inl (by simpa [R] using rh.trans (congrArg some h))
    have mark : marked g.mate s(u,v) := edge ▸ (marked_pair _ g.invol ..).mpr rfl
    have unmark : ¬marked g.mate s(B.f z,B.f j) := fun hh => B.external z j ((marked_pair _ g.invol ..).mp hh)
    refine (show ∃Q, P.Perm Q ∧ AtMost 1 P Q ∧ EdgeChain e Q ∧ IsEnd Q (g.mate (B.f t)) ∧
      matchingEdges g.mate P=matchingEdges g.mate Q+{s(B.f t,g.mate (B.f t))} from ?_)
    refine ⟨R++L,p ▸ List.perm_append_comm,⟨edges L+edges R,{s(u,v)},{s(B.f z,B.f j)},by rw [p,old]; abel,?_,by simp,by simp⟩,
      PosaExchange.joins le.2.1 le.1 rl lh (CubicTrap.PentagonFactor.SaturatedRouting.rim_adj B close),out,?_⟩
    · rw [new]; abel
    · simp only [matchingEdges,p,old,new,Multiset.filter_add,Multiset.filter_singleton,mark,
        unmark,if_true,if_false,Multiset.empty_eq_zero,add_zero,edge,(marked_pair g.mate g.invol (B.f t) (g.mate (B.f t))).mpr rfl]
      abel
  rcases CubicTrap.PentagonFactor.used_oriented used with direct|back
  · exact cut direct (.inr rfl) rfl
  · exact cut back (.inl rfl) Sym2.eq_swap

/-- Once both ends lie on the once-open pentagon, every one of its four
surviving matching partners is exposable. All preparatory turns and the
exchange retain an initially absent matching edge. -/
theorem once_open_short (g : Frame α ι e) (B : Rim e g.mate)
    {k a b c z t : Port} {X Y : List α}
    (uniq : [k,a,b,c,z].Nodup) (joinOk : legal k (a,b) (c,z)=true) (nt : t≠k) :
    let P := path B [B.f k] ⟨(a,b),X⟩ ⟨(c,z),Y⟩
    EdgeChain e P → Uses P (B.f t) (g.mate (B.f t)) →
    ∃ U V T, Reach e P U ∧ U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ Reach e V T ∧
      IsEnd T (g.mate (B.f t)) ∧ matchingEdges g.mate P=matchingEdges g.mate U ∧
      (matchingEdges g.mate U=matchingEdges g.mate V ∨ matchingEdges g.mate U=matchingEdges g.mate V+{s(B.f t,g.mate (B.f t))}) ∧
      matchingEdges g.mate P=matchingEdges g.mate T+{s(B.f t,g.mate (B.f t))} ∧
      (P=U ∨ U∈rightMoves e P) ∧ (V=T ∨ T∈rightMoves e V) := by
  classical
  intro P lg used
  have head : P.head?=some (B.f k) := rfl
  have last : P.getLast?=some (B.f z) := (CubicTrap.PentagonFactor.SaturatedRouting.joinData B [B.f k] ⟨(a,b),X⟩ ⟨(c,z),Y⟩ rfl).2
  rcases dichotomy k a b c z uniq joinOk with spec|closed|⟨tail,closed⟩
  · have hit : exitPort k (a,b) (c,z) t=true := by
      rw [(port_table k a b c z uniq t).2]
      simp [exitMask,spec,nt]
    obtain ⟨Q,pm,_,cost,leg,matchQ,out⟩ := (realize_at_root g B [B.f k] ⟨(a,b),X⟩ ⟨(c,z),Y⟩ rfl lg).2 hit
    obtain ⟨T,mov,lt,drop⟩ := CubicTrap.PentagonFactor.SaturatedRouting.exit_drop g leg out
    exact ⟨P,Q,T,.start,pm,cost,leg,.right .start mov,.inr lt,rfl,.inl matchQ,matchQ.trans drop,.inl rfl,.inr mov⟩
  · obtain ⟨Q,pm,⟨s,u,v,eq1,eq2,lu,lv⟩,leg,tip,rest⟩ := open_at_match g B head last closed lg used
    exact ⟨P,Q,Q,.start,pm,⟨s,u,v,eq1,eq2,by omega,by omega⟩,leg,.start,tip,rfl,.inr rest,rest,.inl rfl,.inl rfl⟩
  · let s : StrandRoutes.Order := ⟨k,a,b,c,z⟩
    have can : StrandRoutes.near s.z s.b=true := by simpa [StrandRoutes.near,s,rim,or_comm] using tail
    have pv := CubicTrap.PentagonFactor.StrandRoutes.tail_pivot B (s:=s) [B.f k] X Y can
    let U := s.tailTurn.path B [B.f k] X Y.reverse
    have mov : U∈rightMoves e P := pv.move
    have matchU : matchingEdges g.mate P=matchingEdges g.mate U := by
      have same := matchCount_neutral g.mate g.invol pv.balance (B.external b z) (B.external b c)
      exact (neutral_right g lg mov same.symm).1
    have markedT := (marked_pair g.mate g.invol (B.f t) (g.mate (B.f t))).mpr rfl
    have ut : Uses U (B.f t) (g.mate (B.f t)) := by
      have hh : s(B.f t,g.mate (B.f t))∈matchingEdges g.mate P := Multiset.mem_filter.mpr ⟨used,markedT⟩
      rw [matchU] at hh
      exact (Multiset.mem_filter.mp hh).1
    have leg := reach_path g.symm lg (.right .start mov)
    obtain ⟨Q,pm,⟨sh,u,v,eq1,eq2,lu,lv⟩,lq,tip,rest⟩ := open_at_match g B (P:=U) (j:=k) rfl pv.last closed leg ut
    exact ⟨U,Q,Q,.right .start mov,pm,⟨sh,u,v,eq1,eq2,by omega,by omega⟩,lq,.start,tip,matchU,.inr rest,matchU.trans rest,.inr mov,.inl rfl⟩

theorem once_open_access (g : Frame α ι e) (B : Rim e g.mate)
    {k a b c z t : Port} {X Y : List α}
    (uniq : [k,a,b,c,z].Nodup) (joinOk : legal k (a,b) (c,z)=true) (nt : t≠k) :
    let P := path B [B.f k] ⟨(a,b),X⟩ ⟨(c,z),Y⟩
    EdgeChain e P → Uses P (B.f t) (g.mate (B.f t)) →
    ∃ U V T, Reach e P U ∧ U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ Reach e V T ∧
      IsEnd T (g.mate (B.f t)) ∧ matchingEdges g.mate P=matchingEdges g.mate U ∧
      (matchingEdges g.mate U=matchingEdges g.mate V ∨ matchingEdges g.mate U=matchingEdges g.mate V+{s(B.f t,g.mate (B.f t))}) ∧
      matchingEdges g.mate P=matchingEdges g.mate T+{s(B.f t,g.mate (B.f t))} := by
  intro P lg ut
  obtain ⟨U,V,T,pre,pm,cost,leg,post,tip,eq₁,eq₂,eq₃,_,_⟩ := once_open_short g B uniq joinOk nt lg ut
  exact ⟨U,V,T,pre,pm,cost,leg,post,tip,eq₁,eq₂,eq₃⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.once_open_access
