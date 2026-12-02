import MeetingModel
import MeetingTable
import ClosedStrandTarget
import AdverseExchange
import SwitchNormal

namespace CubicTrap.PentagonFactor.MeetingRoutes
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves HaarPentagon
open private CubicTrap.PentagonFactor.guarded_chain CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
variable {α ι : Type} {e : α → α → Bool}

private theorem occupied (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {i j t : Port} {h : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (front : P.head?=some (C.f i))
    (back : P.getLast?=some (C.f j)) (center : C.f t∈P) (mem : g.mate (C.f t)∈P)
    (off : h∉P) (sees : e (g.mate (C.f t)) h=true) : Uses P (C.f t) (g.mate (C.f t)) := by
  let v := g.mate (C.f t)
  obtain ⟨x,y,xy,vx,vy⟩ := interior_two nd mem
    (fun z => C.external t i (Option.some.inj (z.symm.trans front)))
    (fun z => C.external t j (Option.some.inj (z.symm.trans back)))
  have nxt : e v (C.f t)=true := g.symm _ _ ((g.adj ..).mpr (.inl rfl))
  have alts := CubicTrap.SwitchGeometry.frame_subcubic g v x y (C.f t) h
    (uses_legal g.symm leg vx) (uses_legal g.symm leg vy) nxt sees
  rcases alts with eqv|eqv|eqv|eqv|eqv|eqv
  · exact (xy eqv).elim
  · rw [eqv] at vx; exact uses_symm vx
  · exact (off (eqv ▸ uses_mem_right vx)).elim
  · rw [eqv] at vy; exact uses_symm vy
  · exact (off (eqv ▸ uses_mem_right vy)).elim
  · exact (off (eqv ▸ center)).elim

/-- When both ends meet in one full pentagon, the mate of every used port
can be exposed without inserting the forbidden matching edge. -/
theorem guarded_used_port [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate)
    {P : List α} {i j t : Port} {f : α} (nd : P.Nodup) (leg : EdgeChain e P)
    (cover : ∀k,C.f k∈P) (front : P.head?=some (C.f i)) (back : P.getLast?=some (C.f j))
    (crossed : Uses P (C.f t) (g.mate (C.f t))) (safe : ¬Uses P f (g.mate f)) :
    let cut:=withoutEdge e f (g.mate f)
    (∃k≤3,∃Q,Rotations cut k P Q ∧ Outcome cut C.f (g.mate (C.f t)) Q) ∧
      ∃Q n,n<P.length+3 ∧ Rotations cut n P Q ∧
        GuardedTurns e (fun X => ¬Uses X f (g.mate f)) P Q ∧ IsEnd Q (g.mate (C.f t)) := by
  let cut:=withoutEdge e f (g.mate f)
  have mem := uses_mem_right crossed
  obtain ⟨s,shape,ad,flag⟩ := model g C nd leg cover front back crossed
  have rim (a b : Port) (cl : StrandRoutes.near a b=true) : cut (C.f a) (C.f b)=true := by
    apply CubicTrap.PentagonFactor.clear_rim g
    · rcases of_decide_eq_true cl with h|h
      · exact (C.adj ..).mpr (.inr (.inl (congrArg C.f h)))
      · exact (C.adj ..).mpr (.inl (congrArg C.f h))
    · exact fun eqv => C.external a b eqv.symm
  have sol := two_end_meeting (m:=g.mate) rim s ad t flag
  rw [←shape] at sol
  refine ⟨sol,?_⟩
  obtain ⟨k,bnd,Q,mv,dn⟩ := sol
  have pos : 0<P.length := List.length_pos_iff.mpr (fun eqv => by simp [eqv] at front)
  rcases dn with hit|⟨a,b,ha,hb,close⟩
  · exact ⟨Q,k,by omega,mv,shielded_trace safe mv.reach,hit⟩
  · have symm (x y : α) (ed : cut x y=true) : cut y x=true := by
      simp only [cut,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ed ⊢
      exact ⟨g.symm _ _ ed.1,fun eqv => ed.2 ((Sym2.eq_swap ..).trans eqv)⟩
    have lQ := reach_path symm (CubicTrap.PentagonFactor.guarded_chain _ _ leg safe) mv.reach
    have perm := reach_perm mv.reach
    obtain ⟨T,n,nb,rot,en⟩ := closed_expose_bounded lQ ha hb (symm _ _ (rim _ _ close)) (perm.mem_iff.mpr mem)
    have len := perm.length_eq
    exact ⟨T,k+n,by omega,mv.trans rot,shielded_trace safe (mv.trans rot).reach,en⟩

/-- If both tips are on a full pentagon and the mate of a port sees the hole,
guarded two-ended rotations alone expose that mate. Within three turns
one either exposes the mate or makes the ends rim-adjacent. -/
theorem guarded_meeting [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate)
    {P : List α} {i j t : Port} {h f : α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀v,v∈P ↔ v≠h)
    (cover : ∀k,C.f k∈P) (front : P.head?=some (C.f i)) (back : P.getLast?=some (C.f j))
    (sees : e (g.mate (C.f t)) h=true) (safe : ¬Uses P f (g.mate f)) :
    let cut:=withoutEdge e f (g.mate f)
    (∃k≤3,∃Q,Rotations cut k P Q ∧ Outcome cut C.f (g.mate (C.f t)) Q) ∧
      ∃Q n,n<P.length+3 ∧ Rotations cut n P Q ∧
        GuardedTurns e (fun X => ¬Uses X f (g.mate f)) P Q ∧ IsEnd Q (g.mate (C.f t)) := by
  have off : h∉P := fun hh => ((span h).mp hh) rfl
  have mem : g.mate (C.f t)∈P := (span _).mpr (fun eqv => by
    have loop := sees; rw [←eqv] at loop
    rcases (g.adj _ _).mp loop with m|⟨_,m|m⟩
    · exact g.outside _ (congrArg g.block m.symm)
    all_goals exact (show ∀q : Port, q≠q+1 by decide) _ m)
  have crossed := occupied g C nd leg front back (cover t) mem off sees
  exact guarded_used_port g C nd leg cover front back crossed safe

/-- A two-ended arrival at a hole-facing pentagon implies the full repair of
the prescribed original labelled path, with a zero-cost intermediate exchange. -/
theorem full_repair_after_meeting [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) {P Q : List α} {i j t : Port} {h f : α}
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : P.Nodup) (leg : EdgeChain e P)
    (span : ∀v,v∈P ↔ v≠h) (arrived : Reach e P Q) (cover : ∀k,C.f k∈Q)
    (front : Q.head?=some (C.f i)) (back : Q.getLast?=some (C.f j))
    (sees : e (g.mate (C.f t)) h=true) (safe : ¬Uses Q f (g.mate f)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  have perm := reach_perm arrived
  obtain ⟨_,T,_,_,_,trace,ends⟩ := guarded_meeting g C (perm.nodup_iff.mpr nd)
    (reach_path g.symm leg arrived) (fun v=>perm.mem_iff.trans (span v)) cover front back sees safe
  have reached := tailReach arrived trace.reach
  exact TwoExchangeExposure.full G h rep nd span
    ⟨T,T,reached,.refl _,⟨edges T,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm leg reached,T,_,.start,ends,sees⟩

end CubicTrap.PentagonFactor.MeetingRoutes
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.guarded_meeting
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.guarded_used_port
#print axioms CubicTrap.PentagonFactor.MeetingRoutes.full_repair_after_meeting
