import FirstContactMeeting

namespace CubicTrap.PentagonFactor.PortApproach

open MeetingRoutes ContactMeeting Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.PortApproach.prependStep
  CubicTrap.PentagonFactor.PortApproach.prefixedRight
  CubicTrap.PentagonFactor.PortApproach.direct_step from ApproachGeometry
open private CubicTrap.PentagonFactor.PortApproach.arm_run from ApproachArms
open private CubicTrap.PentagonFactor.SaturatedRouting.lift_move from SaturatedGates
open private CubicTrap.PentagonFactor.MeetingRoutes.turn_phys from MeetingRoutes
open private CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
open private CubicTrap.PentagonFactor.ContactMeeting.land
  CubicTrap.PentagonFactor.ContactMeeting.outside_tip from FirstContactMeeting
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop
variable {α ι : Type} {e k : α → α → Bool}

/-- The port-word data from the initial arm, with no ownership constraint
on the vertex at the target end of the matching edge. -/
structure Portal [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate) (f : α) (L : List α) where
  source : Rim e g.mate
  stem : List α
  word : Layout (Gaps α)
  port : Port
  arrival : Port
  shape : L=stem++expr source.f g.mate word
  link : g.mate (source.f port)=C.f arrival
  allowed : withoutEdge e f (g.mate f) (source.f port) (g.mate (source.f port))=true
  test : reachPort (depth (mask word)) (mask word) port=true

private theorem prep_external {m : α → α} (B : Rim e m) (A : List α) (t : Port)
    (rim : ∀i j,near i j=true → k (B.f i) (B.f j)=true)
    (n : Nat) (s : Layout (Gaps α)) (pass : reachPort n (mask s) t=true)
    (external : m (B.f t)∉A++expr B.f m s) :
    ∃d≤n, ∃U, RightRun k m 0 d (A++expr B.f m s) U ∧ U.getLast?=some (B.f t) := by
  have immediate (w : Layout (Gaps α)) (go : ready (mask w) t=true)
      (out : m (B.f t)∉A++expr B.f m w) : (A++expr B.f m w).getLast?=some (B.f t) := by
    simp only [ready,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at go
    rcases go with direct|⟨ tip,_ ⟩
    · obtain ⟨Q,step,last⟩ := CubicTrap.PentagonFactor.PortApproach.direct_step rim w t direct
      have perm := reach_perm (Reach.right Reach.start step)
      exact (out (List.mem_append_right A (perm.mem_iff.mp (List.mem_of_getLast? last)))).elim
    · change w.z=t at tip
      have last:= expr_last B.f m w
      exact (List.getLast?_append_of_ne_nil _ (by intro eqv; rw [eqv] at last; cases last)).trans
        (last.trans (congrArg (fun p=>some (B.f p)) tip))
  induction n generalizing s with
  | zero => exact ⟨0,by omega,_,.start (Nat.zero_le _),immediate s pass external⟩
  | succ n ih =>
    simp only [reachPort,Bool.or_eq_true] at pass
    rcases pass with go|next
    · exact ⟨0,by omega,_,.start (Nat.zero_le _),immediate s go external⟩
    · obtain ⟨i,_,test⟩:=List.any_eq_true.mp next
      simp only [Bool.and_eq_true] at test
      obtain ⟨turn,rest⟩:=test
      have step:=CubicTrap.PentagonFactor.SaturatedRouting.lift_move A
        (CubicTrap.PentagonFactor.MeetingRoutes.turn_phys (m:=m) rim s i turn)
      have perm:=reach_perm (Reach.right Reach.start step)
      obtain ⟨d,bd,U,run,last⟩:=ih (s.turn rv i) (by simpa only [mask_turn] using rest)
        (fun mem=>external (perm.mem_iff.mp mem))
      exact ⟨1+d,by omega,U,CubicTrap.PentagonFactor.PortApproach.prependStep step run,last⟩

/-- With an internal mate the arm can land inside the target. With an
external mate it can expose the actual departure port one turn sooner. -/
private theorem prepare [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate)
    {f : α} {L : List α} (p : Portal g C f L) (nd : L.Nodup) (leg : EdgeChain e L) :
    ∃d U z, RightRun (withoutEdge e f (g.mate f)) g.mate 0 d L U ∧ U.getLast?=some z ∧
      ((d≤depth (mask p.word)+1 ∧ ∃i,z=C.f i) ∨
       (d≤depth (mask p.word) ∧ ∃i, C.f i∉L ∧ z=g.mate (C.f i) ∧
        withoutEdge e f (g.mate f) z (C.f i)=true)) := by
  by_cases own : C.f p.arrival∈L
  · let a : ArmApproach g C f L := ⟨p.source,p.stem,p.word,p.port,p.arrival,p.shape,p.link,own,p.allowed,p.test⟩
    obtain ⟨d,b,U,i,run,last⟩:=CubicTrap.PentagonFactor.PortApproach.arm_run g C f a nd leg
    exact ⟨d,U,_,run,last,.inl ⟨b,i,rfl⟩⟩
  · have rim (i j : Port) (yes : near i j=true) :
        withoutEdge e f (g.mate f) (p.source.f i) (p.source.f j)=true := by
      apply CubicTrap.PentagonFactor.clear_rim g
      · rcases of_decide_eq_true yes with hh|hh
        · exact (p.source.adj ..).mpr (.inr (.inl (congrArg p.source.f hh)))
        · exact (p.source.adj ..).mpr (.inl (congrArg p.source.f hh))
      · exact fun eqv=>p.source.external i j eqv.symm
    have outside : g.mate (p.source.f p.port)∉p.stem++expr p.source.f g.mate p.word := by
      rwa [←p.shape,p.link]
    obtain ⟨d,b,U,run,last⟩:=prep_external p.source p.stem p.port rim _ p.word p.test outside
    have eqv := (congrArg g.mate p.link).symm.trans (g.invol _)
    exact ⟨d,U,_,p.shape ▸ run,last,.inr ⟨b,p.arrival,own,eqv.symm,p.link ▸ p.allowed⟩⟩

/-- The two accepted source-word departures suffice, including when one or
both target-side mates are outside their respective arms. At most one
whole-path arrival is needed per external mate after independent preparation. -/
theorem unrestricted_departures [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) (L M R : List α) {h f : α} {exit : Port}
    (left : Portal g C f L) (right : Portal g C f R)
    (longL : 2≤L.length) (longR : 2≤R.length)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : ((L.reverse++M)++R).Nodup)
    (leg : EdgeChain e ((L.reverse++M)++R)) (span : ∀v,v∈((L.reverse++M)++R) ↔ v≠h)
    (cover : ∀i,C.f i∈((L.reverse++M)++R)) (sees : e (g.mate (C.f exit)) h=true)
    (safe : ¬Uses ((L.reverse++M)++R) f (g.mate f)) :
    (∃n≤depth (mask left.word)+depth (mask right.word)+2, ∃Q i j,
      Rotations (withoutEdge e f (g.mate f)) n ((L.reverse++M)++R) Q ∧
      Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 ((L.reverse++M)++R) := by
  let k:=withoutEdge e f (g.mate f)
  have sub (x y : α) : k x y=true → e x y=true := withoutEdge_le e f (g.mate f)
  have leftLeg : EdgeChain e L := (List.chain'_reverse.mp (List.chain'_append.mp
    (List.chain'_append.mp leg).1).1).imp (fun _ _ ed=>g.symm _ _ ed)
  obtain ⟨d,U,a,lu,ut,flagsL⟩:=prepare g C left (List.nodup_reverse.mp nd.of_append_left.of_append_left) leftLeg
  obtain ⟨s,V,b,rv,vt,flagsR⟩:=prepare g C right nd.of_append_right (List.chain'_append.mp leg).2.1
  let T:=(U.reverse++M)++V
  have first : Rotations k d ((L.reverse++M)++R) ((U.reverse++M)++R) := by
    simpa [List.reverse_append,List.append_assoc] using SwitchGeometry.reverse_run
      (CubicTrap.PentagonFactor.PortApproach.prefixedRight (R.reverse++M.reverse) lu).rotations
  have run : Rotations k (d+s) ((L.reverse++M)++R) T :=
    first.trans (CubicTrap.PentagonFactor.PortApproach.prefixedRight (U.reverse++M) rv).rotations
  have perm:=reach_perm run.reach
  have pl:=reach_perm lu.rotations.reach
  have pr:=reach_perm rv.rotations.reach
  have nn:=perm.nodup_iff.mpr nd
  have tl:=reach_path g.symm leg (CubicTrap.PentagonFactor.Reach.change_relation run.reach sub)
  have cov (i) : C.f i∈T := perm.mem_iff.mpr (cover i)
  have atA : T.head?=some a := by simp [T,List.head?_append,ut]
  have atB : T.getLast?=some b := (List.getLast?_append_of_ne_nil _ (by rintro rfl; cases vt)).trans vt
  have missR (i : Port) (out : C.f i∉R) : ¬Uses T (C.f i) b :=
    CubicTrap.PentagonFactor.ContactMeeting.outside_tip (pr.length_eq ▸ longR) nn vt
      (fun mem=>out (pr.mem_iff.mp mem))
  have missL (i : Port) (out : C.f i∉L) : ¬Uses T.reverse (C.f i) a := by
    have tr : T.reverse=(V.reverse++M.reverse)++U := by simp [T,List.reverse_append,List.append_assoc]
    rw [tr]
    exact CubicTrap.PentagonFactor.ContactMeeting.outside_tip (pl.length_eq ▸ longL) (tr ▸ List.nodup_reverse.mpr nn)
      ut (fun mem=>out (pl.mem_iff.mp mem))
  have distinct : a≠b := by
    rintro rfl
    exact (List.nodup_append.mp nn).2.2 (List.mem_append_left M (List.mem_reverse.mpr
      (List.mem_of_getLast? ut))) (List.mem_of_getLast? vt)
  have met : ∃n≤depth (mask left.word)+depth (mask right.word)+2, ∃Q i j,
      Rotations k n ((L.reverse++M)++R) Q ∧ Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j) := by
    rcases flagsL with ⟨db,i,ai⟩|⟨db,i,oi,ai,ei⟩ <;>
      rcases flagsR with ⟨sb,j,bj⟩|⟨sb,j,oj,bj,ej⟩
    · exact ⟨d+s,by omega,T,i,j,run,ai ▸ atA,bj ▸ atB⟩
    · obtain ⟨v,Q,piv⟩:=CubicTrap.PentagonFactor.ContactMeeting.land g C tl atB (cov j) bj ej (missR j oj)
      exact ⟨d+s+1,by omega,Q,i,v,.right run piv.move,
        (right_change piv.move).1.symm.trans (ai ▸ atA),piv.last⟩
    · have rev:=(List.chain'_reverse.mpr (tl.imp (fun _ _ ed=>g.symm _ _ ed)))
      obtain ⟨v,Q,piv⟩:=CubicTrap.PentagonFactor.ContactMeeting.land g C rev
        (by simpa using atA : T.reverse.getLast?=some a) (List.mem_reverse.mpr (cov i)) ai ei (missL i oi)
      exact ⟨d+s+1,by omega,Q.reverse,v,j,.left run piv.move,by simpa using piv.last,by
        rw [List.getLast?_reverse,←(right_change piv.move).1,List.head?_reverse,atB,bj]⟩
    · have ml : ¬Uses T (C.f i) a := by simpa only [Uses,reverse_edges] using (missL i oi)
      obtain ⟨n,small,Q,v,w,mv,hd,tl⟩:=meet_ready g C sub tl cov atA atB distinct
        (.inr ⟨i,ai,ei,ml⟩) (.inr ⟨j,bj,ej,missR j oj⟩)
      exact ⟨d+s+n,by omega,Q,v,w,run.trans mv,hd,tl⟩
  obtain ⟨n,bnd,Q,i,j,rr,hd,tail⟩:=met
  have trace:=shielded_trace safe rr.reach
  exact ⟨⟨n,bnd,Q,i,j,rr,hd,tail⟩,full_repair_after_meeting G g C rep nd leg span trace.reach
    (fun i=>(reach_perm trace.reach).mem_iff.mpr (cover i)) hd tail sees
    (CubicTrap.HaarPentagon.last_guard safe trace)⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.unrestricted_departures
