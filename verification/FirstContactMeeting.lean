import ApproachArms
import ArmInsertion

namespace CubicTrap.PentagonFactor.ContactMeeting

open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves MeetingRoutes
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop
open private CubicTrap.Alternating.first_uses from LadderDegree

variable {α ι : Type} {e k : α → α → Bool}

/-- A tip on the target, or an allowed unused matching chord into it. -/
def Ready (g : Frame α ι e) (C : Rim e g.mate) (k : α → α → Bool)
    (P : List α) (z : α) : Prop :=
  (∃i, z = C.f i) ∨ ∃i, z = g.mate (C.f i) ∧ k z (C.f i) = true ∧ ¬Uses P (C.f i) z

/-- Any usable edge into the target certifies readiness. A rim edge starts
in the target. For a matching chord the absence of that edge is essential. -/
theorem ready_of_contact (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {z : α}
    {i : Port} (sub : ∀a b, k a b=true → e a b=true)
    (touch : k z (C.f i)=true) (unused : ¬Uses P (C.f i) z) : Ready g C k P z := by
  rcases (C.adj i z).mp (g.symm _ _ (sub _ _ touch)) with h|h|h
  · exact .inl ⟨_,h⟩
  · exact .inl ⟨_,h⟩
  · exact .inr ⟨i,h,touch,unused⟩

private theorem ready_reverse (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {z : α}
    (r : Ready g C k P z) : Ready g C k P.reverse z := by
  simpa only [Ready,Uses,reverse_edges] using r

private theorem land (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {z : α} {i : Port}
    (leg : EdgeChain e P) (tip : P.getLast?=some z) (mem : C.f i∈P)
    (mate : z=g.mate (C.f i)) (live : k z (C.f i)=true) (unused : ¬Uses P (C.f i) z) :
    ∃j Q, Pivot k P z (C.f i) (C.f j) Q := by
  obtain ⟨y,Q,piv⟩ := pivot_at tip mem (fun eqv => C.external i i (mate.symm.trans eqv.symm)) live
  have used := CubicTrap.SwitchGeometry.pivot_used piv
  rcases (C.adj i y).mp (uses_legal g.symm leg used) with rim|rim|other
  · exact ⟨_,Q,rim ▸ piv⟩
  · exact ⟨_,Q,rim ▸ piv⟩
  · exact (unused ((other.trans mate.symm) ▸ used)).elim

/-- Distinct ready tips meet in the named pentagon in at most two rotations.
The chords may interlace in the linear order, and their pivots may lie on the
other arm. The theorem also applies when one or both tips are already there. -/
theorem meet_ready (g : Frame α ι e) (C : Rim e g.mate) {P : List α} {a b : α}
    (sub : ∀x y,k x y=true → e x y=true) (leg : EdgeChain e P) (cover : ∀i,C.f i∈P)
    (front : P.head?=some a) (back : P.getLast?=some b) (different : a≠b)
    (left : Ready g C k P a) (right : Ready g C k P b) :
    ∃n≤2, ∃Q i j, Rotations k n P Q ∧ Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j) := by
  -- Land the right tip first. Only the inserted matching chord can alter an
  -- absence certificate belonging to the waiting tip.
  have first : ∃n≤1, ∃Q j, Rotations k n P Q ∧ Q.head?=some a ∧
      Q.getLast?=some (C.f j) ∧ Ready g C k Q a := by
    rcases right with ⟨j,hj⟩|⟨j,hj,live,absent⟩
    · exact ⟨0,by decide,P,j,.start,front,by rw [back,hj],left⟩
    · obtain ⟨t,Q,piv⟩ := land g C leg back (cover j) hj live absent
      refine ⟨1,by decide,Q,t,.right .start piv.move,(right_change piv.move).1.symm.trans front,piv.last,?_⟩
      rcases left with inside|⟨i,hi,gate,miss⟩
      · exact .inl inside
      · refine .inr ⟨i,hi,gate,piv.keeps_absent miss ?_⟩
        intro eqv
        rcases Sym2.eq_iff.mp eqv with eq|eq
        · exact different eq.2
        · exact C.external j i (hj.symm.trans eq.1.symm)
  obtain ⟨n,nb,Q,j,run,hq,tq,armed⟩ := first
  rcases ready_reverse g C armed with ⟨i,hi⟩|⟨i,hi,live,unused⟩
  · exact ⟨n,by omega,Q,i,j,run,by rw [hq,hi],tq⟩
  · have real := reach_path g.symm leg (CubicTrap.PentagonFactor.Reach.change_relation run.reach sub)
    have rev := (List.chain'_reverse.mpr (real.imp (fun _ _ ed => g.symm _ _ ed)))
    have mem := List.mem_reverse.mpr ((reach_perm run.reach).mem_iff.mpr (cover i))
    obtain ⟨t,T,piv⟩ := land g C rev (by simpa using hq : Q.reverse.getLast?=some a) mem hi live unused
    exact ⟨n+1,by omega,T.reverse,t,j,.left run piv.move,by simpa using piv.last,by
      rw [List.getLast?_reverse,←(right_change piv.move).1,List.head?_reverse,tq]⟩

/-- A ready pair reached by independent rooted preparations gives a protected
meeting on the full ordering and a repair of the original, labelled path. -/
theorem two_arm_contacts [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e) (C : Rim e g.mate)
    (L M R U V : List α) {h f a b : α} {exit : Port}
    (lu : Rooted (withoutEdge e f (g.mate f)) L U) (rv : Rooted (withoutEdge e f (g.mate f)) R V)
    (ut : U.getLast?=some a) (vt : V.getLast?=some b)
    (left : Ready g C (withoutEdge e f (g.mate f)) ((U.reverse++M)++V) a)
    (right : Ready g C (withoutEdge e f (g.mate f)) ((U.reverse++M)++V) b)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : ((L.reverse++M)++R).Nodup)
    (leg : EdgeChain e ((L.reverse++M)++R)) (span : ∀v,v∈((L.reverse++M)++R) ↔ v≠h)
    (cover : ∀i,C.f i∈((L.reverse++M)++R)) (sees : e (g.mate (C.f exit)) h=true)
    (safe : ¬Uses ((L.reverse++M)++R) f (g.mate f)) :
    (∃n≤2, ∃Q i j, Rotations (withoutEdge e f (g.mate f)) n ((U.reverse++M)++V) Q ∧
      Q.head?=some (C.f i) ∧ Q.getLast?=some (C.f j)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 ((L.reverse++M)++R) := by
  have prep := join_rooted_arms L M R U V lu rv
  have perm := reach_perm prep
  have legal := reach_path g.symm leg (CubicTrap.PentagonFactor.Reach.change_relation prep
    (fun _ _ => withoutEdge_le e f (g.mate f)))
  have nn := perm.nodup_iff.mpr nd
  have different : a≠b := by
    rintro rfl
    exact (List.nodup_append.mp nn).2.2 (List.mem_append_left M (List.mem_reverse.mpr
      (List.mem_of_getLast? ut))) (List.mem_of_getLast? vt)
  obtain ⟨n,bound,Q,i,j,run,head,tail⟩ := meet_ready g C (fun _ _ => withoutEdge_le e f (g.mate f))
    legal (fun i => perm.mem_iff.mpr (cover i)) (by simp [List.head?_append,ut])
    ((List.getLast?_append_of_ne_nil _ (by rintro rfl; cases vt)).trans vt) different left right
  have trace := shielded_trace safe (tailReach prep run.reach)
  exact ⟨⟨n,bound,Q,i,j,run,head,tail⟩,full_repair_after_meeting G g C rep nd leg span trace.reach
    (fun i=>(reach_perm trace.reach).mem_iff.mpr (cover i)) head tail sees
    (CubicTrap.HaarPentagon.last_guard safe trace)⟩

/-- The used neighbour of the tip is in its arm, whatever is attached
before the arm. This turns an arm-external contact into a whole-path chord. -/
private theorem outside_tip {A D : List α} {z q : α} (long : 2≤D.length)
    (nd : (A++D).Nodup) (tip : D.getLast?=some z) (outside : q∉D) :
    ¬Uses (A++D) q z := by
  intro used
  have vr : D.reverse.head?=some z := by simpa using tip
  obtain ⟨s,hs⟩ := List.head?_eq_some_iff.mp vr
  cases s with
  | nil => have len := congrArg List.length hs; simp at len; omega
  | cons v s =>
    have form : (A++D).reverse=z::v::(s++A.reverse) := by simp [List.reverse_append,hs]
    have nr := form ▸ List.nodup_reverse.mpr nd
    have u : Uses ((A++D).reverse) z q := by simpa only [Uses,reverse_edges] using uses_symm used
    have eqv : v=q := Option.some.inj ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nr).1).mp (form ▸ u))
    exact outside (List.mem_reverse.mp (by simp [hs,eqv]))

/-- The block is touched if an independently attainable tip belongs to it,
or if that tip has an allowed edge to a port outside the original arm. -/
def CanTouch (C : Rim e m) (k : α → α → Bool) (A : List α) : Prop :=
  ∃U z, Rooted k A U ∧ U.getLast?=some z ∧
    ((∃i, z=C.f i) ∨ ∃i, C.f i∉A ∧ k z (C.f i)=true)

/-- A common block in the two arm-specific contact sets implies repair.
Contacts may be tested against the original arm supports separately,
before either preparation. No restriction on the intervening path is needed. -/
theorem common_external_target [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) (L M R : List α) {h f : α} {exit : Port}
    (longL : 2≤L.length) (longR : 2≤R.length)
    (left : CanTouch C (withoutEdge e f (g.mate f)) L)
    (right : CanTouch C (withoutEdge e f (g.mate f)) R)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : ((L.reverse++M)++R).Nodup)
    (leg : EdgeChain e ((L.reverse++M)++R)) (span : ∀v,v∈((L.reverse++M)++R) ↔ v≠h)
    (cover : ∀i,C.f i∈((L.reverse++M)++R)) (sees : e (g.mate (C.f exit)) h=true)
    (safe : ¬Uses ((L.reverse++M)++R) f (g.mate f)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 ((L.reverse++M)++R) := by
  obtain ⟨U,a,lu,ut,aa⟩ := left
  obtain ⟨V,b,rv,vt,bb⟩ := right
  have prep:=join_rooted_arms L M R U V lu rv
  have nn:=(reach_perm prep).nodup_iff.mpr nd
  have lp:=reach_perm lu.reach
  have rp:=reach_perm rv.reach
  have ld:2≤U.length:=lp.length_eq ▸ longL
  have rd:2≤V.length:=rp.length_eq ▸ longR
  apply (two_arm_contacts G g C L M R U V lu rv ut vt ?_ ?_ rep nd leg span cover sees safe).2
  · rcases aa with inside|⟨i,outside,live⟩
    · exact .inl inside
    · apply ready_of_contact g C (fun _ _=>withoutEdge_le e f (g.mate f)) live
      have reverseForm : ((U.reverse++M)++V).reverse=(V.reverse++M.reverse)++U := by
        simp [List.reverse_append,List.append_assoc]
      have missing := outside_tip ld (reverseForm ▸ List.nodup_reverse.mpr nn) ut (fun u=>outside (lp.mem_iff.mp u))
      simpa only [←reverseForm,Uses,reverse_edges] using missing
  · rcases bb with inside|⟨i,outside,live⟩
    · exact .inl inside
    · exact ready_of_contact g C (fun _ _=>withoutEdge_le e f (g.mate f)) live
        (outside_tip rd nn vt (fun v=>outside (rp.mem_iff.mp v)))

end CubicTrap.PentagonFactor.ContactMeeting

#print axioms CubicTrap.PentagonFactor.ContactMeeting.common_external_target
#print axioms CubicTrap.PentagonFactor.ContactMeeting.meet_ready
#print axioms CubicTrap.PentagonFactor.ContactMeeting.two_arm_contacts
