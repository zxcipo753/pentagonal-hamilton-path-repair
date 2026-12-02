import ApproachTable
import MeetingRepair
import SaturatedGates
namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.MeetingRoutes.turn_phys from MeetingRoutes
open private CubicTrap.PentagonFactor.SaturatedRouting.lift_move from SaturatedGates
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop
open private CubicTrap.Alternating.pair_mem from LadderLocal
open private CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
variable {α ι : Type} {e k : α → α → Bool} {f : Port → α} {m : α → α}
private theorem direct_step (rimLive : ∀i j, near i j=true → e (f i) (f j)=true)  (s : Layout (Gaps α)) (t : Port) (h : direct (mask s) t=true) :
    ∃q, q∈rightMoves e (expr f m s) ∧ q.getLast?=some (m (f t)) := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  fin_cases j
  · have h0 : (t=s.a ∧ s.u.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := []
    let more : List α := l ++ [m (f s.b)] ++ [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.a :: (m (f s.a) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.a) (m (f s.a)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨q,pv.move,pv.last⟩
  · have h0 : (t=s.b ∧ s.v.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u
    let more : List α := l ++ [m (f s.c)] ++ [f s.c] ++ form f m s.c s.d s.w ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.b :: (m (f s.b) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.b) (m (f s.b)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨q,pv.move,pv.last⟩
  · have h0 : (t=s.c ∧ s.w.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v
    let more : List α := l ++ [m (f s.d)] ++ [f s.d] ++ form f m s.d s.z s.x ++ [f s.z]
    let q := pre ++ f s.c :: (m (f s.c) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.c) (m (f s.c)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨q,pv.move,pv.last⟩
  · have h0 : (t=s.d ∧ s.x.isSome=true) ∧ near s.z t=true := by
      simpa [mask,Layout.map,Layout.gap,Layout.pivot] using hj
    have ht := h0.1.1
    subst t
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h0.1.2
    let pre : List α := [f s.a] ++ form f m s.a s.b s.u ++ [f s.b] ++ form f m s.b s.c s.v ++ [f s.c] ++ form f m s.c s.d s.w
    let more : List α := l ++ [m (f s.z)] ++ [f s.z]
    let q := pre ++ f s.d :: (m (f s.d) :: more).reverse
    have pv : Pivot e (expr f m s) (f s.z) (f s.d) (m (f s.d)) q := by
      refine ⟨expr_last ..,rimLive _ _ h0.2,pre,more,?_,rfl⟩
      simp [expr,pre,more,hl,List.append_assoc]
    exact ⟨q,pv.move,pv.last⟩

private theorem prefixedRight {m : α → α} {n : Nat} {P Q : List α} (A : List α)
    (run : RightRun k m 0 n P Q) : RightRun k m 0 n (A++P) (A++Q) := by
  induction run with
  | start => exact .start (Nat.zero_le _)
  | step _ mv _ ih => exact .step ih (CubicTrap.PentagonFactor.SaturatedRouting.lift_move A mv) (Nat.zero_le _)

private theorem prependStep {m : α → α} {n : Nat} {P Q T : List α} (mv : Q∈rightMoves k P)
    (run : RightRun k m 0 n Q T) : RightRun k m 0 (1+n) P T := by
  induction run with
  | start => exact .step (.start (Nat.zero_le _)) mv (Nat.zero_le _)
  | step _ nx _ ih => exact .step (ih mv) nx (Nat.zero_le _)

private theorem approachAux (g : Frame α ι e) (B C : Rim e g.mate) (A : List α)
    (t j : Port) (link : g.mate (B.f t)=C.f j)
    (rim : ∀i j,near i j=true → k (B.f i) (B.f j)=true)
    (cross : k (B.f t) (g.mate (B.f t))=true) (sub : ∀a b,k a b=true → e a b=true)
    (n : Nat) (s : Layout (Gaps α)) (ok : reachPort n (mask s) t=true)
    (nd : (A++expr B.f g.mate s).Nodup) (leg : EdgeChain e (A++expr B.f g.mate s))
    (mem : C.f j∈A++expr B.f g.mate s) :
    ∃d≤n+1, ∃Q i, Rotations k d (A++expr B.f g.mate s) Q ∧
      RightRun k g.mate 0 d (A++expr B.f g.mate s) Q ∧ Q.getLast?=some (C.f i) := by
  have last (w : Layout (Gaps α)) : (A++expr B.f g.mate w).getLast?=some (B.f w.z) :=
    (List.getLast?_append_of_ne_nil _ (fun h=>by have hh := expr_last B.f g.mate w; rw [h] at hh; cases hh)).trans (expr_last ..)
  have immediate (w : Layout (Gaps α)) (go : ready (mask w) t=true)
      (nd' : (A++expr B.f g.mate w).Nodup) (leg' : EdgeChain e (A++expr B.f g.mate w))
      (mem' : C.f j∈A++expr B.f g.mate w) :
      ∃Q i, Q∈rightMoves k (A++expr B.f g.mate w) ∧ Q.getLast?=some (C.f i) := by
    simp only [ready,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at go
    rcases go with del|⟨atTip,atRim⟩
    · obtain ⟨Q,mv,back⟩ := direct_step rim w t del
      have nonempty : Q≠[] := by rintro rfl; cases back
      exact ⟨A++Q,j,CubicTrap.PentagonFactor.SaturatedRouting.lift_move A mv,
        (List.getLast?_append_of_ne_nil _ nonempty).trans (back.trans (congrArg some link))⟩
    · change w.z=t at atTip
      have empty : w.x=none := by simpa [mask,Layout.map] using atRim
      have tip : (A++expr B.f g.mate w).getLast?=some (B.f t) := by rw [last,atTip]
      obtain ⟨y,Q,turn⟩ := pivot_at tip mem' (link ▸ B.external t t) (link ▸ cross)
      let pre := A ++ [B.f w.a] ++ form B.f g.mate w.a w.b w.u ++ [B.f w.b] ++
        form B.f g.mate w.b w.c w.v ++ [B.f w.c] ++ form B.f g.mate w.c w.d w.w
      have shape : A++expr B.f g.mate w = pre++B.f w.d::B.f t::[] := by
        simp [pre,expr,empty,atTip,List.append_assoc]
      have used : Uses (A++expr B.f g.mate w) (B.f w.d) (B.f t) := shape ▸ CubicTrap.Alternating.pair_mem pre _ _ []
      have pivotUsed := CubicTrap.SwitchGeometry.pivot_used turn
      rcases (C.adj j y).mp (uses_legal g.symm leg' pivotUsed) with a|a|a
      · exact ⟨Q,_,turn.move,a ▸ turn.last⟩
      · exact ⟨Q,_,turn.move,a ▸ turn.last⟩
      · have eqv : y=B.f t := a.trans ((congrArg g.mate link.symm).trans (g.invol _))
        have useM := uses_symm (eqv ▸ pivotUsed)
        exact (CubicTrap.PentagonFactor.impossible_end nd' (link ▸ B.external t w.d)
          useM (uses_symm used) (.inr tip)).elim
  induction n generalizing s with
  | zero =>
    obtain ⟨Q,i,mv,h⟩ := immediate s ok nd leg mem
    exact ⟨1,by decide,Q,i,.right .start mv,.step (.start (Nat.zero_le _)) mv (Nat.zero_le _),h⟩
  | succ n ih =>
    simp only [reachPort,Bool.or_eq_true] at ok
    rcases ok with done|next
    · obtain ⟨Q,i,mv,h⟩ := immediate s done nd leg mem
      exact ⟨1,by omega,Q,i,.right .start mv,.step (.start (Nat.zero_le _)) mv (Nat.zero_le _),h⟩
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp next
      simp only [Bool.and_eq_true] at hi
      obtain ⟨arc,good⟩ := hi
      have mv := CubicTrap.PentagonFactor.SaturatedRouting.lift_move A
        (CubicTrap.PentagonFactor.MeetingRoutes.turn_phys (m:=g.mate) rim s i arc)
      have step : Rotations k 1 _ _ := .right .start mv
      have pm := reach_perm step.reach
      obtain ⟨d,b,Q,l,run,root,hit⟩ := ih (s.turn rv i) (by simpa only [mask_turn] using good)
        (pm.nodup_iff.mpr nd) (reach_path g.symm leg (CubicTrap.PentagonFactor.Reach.change_relation step.reach sub))
        (pm.mem_iff.mpr mem)
      exact ⟨1+d,by omega,Q,l,step.trans run,prependStep mv root,hit⟩

/-- A single-ended approach to a hole-facing meeting. The tests depend only on
the ordered visits and excursions in the block of the moving endpoint. -/
theorem approach_repair [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (B C : Rim e g.mate) {P : List α} (A : List α) (s : Layout (Gaps α))
    {h f : α} {t j root exit : Port} (shape : P=A++expr B.f g.mate s)
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀v,v∈P ↔ v≠h)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (cover : ∀i,C.f i∈P)
    (front : P.head?=some (C.f root)) (link : g.mate (B.f t)=C.f j)
    (sees : e (g.mate (C.f exit)) h=true) (safe : ¬Uses P f (g.mate f))
    (live : withoutEdge e f (g.mate f) (B.f t) (g.mate (B.f t))=true)
    (passes : reachPort (depth (mask s)) (mask s) t=true) :
    (∃d≤depth (mask s)+1,∃Q i, Rotations (withoutEdge e f (g.mate f)) d P Q ∧
      Q.head?=some (C.f root) ∧ Q.getLast?=some (C.f i)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  subst P
  have rim (a b : Port) (cl : near a b=true) : withoutEdge e f (g.mate f) (B.f a) (B.f b)=true := by
    apply CubicTrap.PentagonFactor.clear_rim g
    · rcases of_decide_eq_true cl with hh|hh
      · exact (B.adj ..).mpr (.inr (.inl (congrArg B.f hh)))
      · exact (B.adj ..).mpr (.inl (congrArg B.f hh))
    · exact fun hh => B.external a b hh.symm
  obtain ⟨d,b,Q,i,mv,run,hit⟩ := approachAux g B C A t j link rim live
    (fun _ _ => withoutEdge_le e f (g.mate f)) _ s passes nd leg (cover j)
  have first := run.head.trans front
  have traced := shielded_trace safe mv.reach
  have perm := reach_perm mv.reach
  exact ⟨⟨d,b,Q,i,mv,first,hit⟩,full_repair_after_meeting G g C rep nd leg span traced.reach
    (fun j=>perm.mem_iff.mpr (cover j)) first hit sees (CubicTrap.HaarPentagon.last_guard safe traced)⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.approach_repair
