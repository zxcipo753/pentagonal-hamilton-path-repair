import AdverseShape
import FinalShield
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves MateForms
open private CubicTrap.PentagonFactor.used_oriented from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem two_prepend {P Q : List α} {h : α} (r : Reach e P Q)
    (k : TwoExchangeExposure e Q h) : TwoExchangeExposure e P h := by
  obtain ⟨U,V,u,v,c,l,x⟩ := k
  exact ⟨U,V,tailReach r u,v,c,l,x⟩

private theorem exposed_now {P : List α} {h : α} (lg : EdgeChain e P) (ex : RotationExposure e P h) :
    TwoExchangeExposure e P h :=
  ⟨P,P,.start,.refl _,⟨edges P,0,0,by simp,by simp,by simp,by simp⟩,lg,ex⟩

private theorem favorable_first (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {h z : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (sup : ∀v,v∈P ↔ v≠h) (hole : g.mate (B.f 1)=h)
    (start : P.head?=some z) (close : e z (g.mate (B.f 3))=true)
    (out : ∀i,z≠B.f i) (off : ¬Uses P (B.f 4) (g.mate (B.f 4)))
    (direction : ∃L T,P=L++B.f 3::g.mate (B.f 3)::T) :
    RotationExposure e P h := by
  obtain ⟨L,T,shape⟩ := direction
  let b := B.f 3
  let d := g.mate b
  let R := T.reverse++d::(b::L.reverse).reverse
  have pv : Pivot e P.reverse z d b R :=
    ⟨by simpa using start,close,T.reverse,L.reverse,by simp [shape,b,d,List.reverse_append,List.append_assoc],rfl⟩
  have turn : Rotations e 1 P R.reverse := Rotations.left .start pv.move
  have gone : ¬Uses R.reverse (B.f 3) (g.mate (B.f 3)) := by
    intro ed
    exact pv.deletes_successor (List.nodup_reverse.mpr nd) (out 3) (uses_symm (by simpa [Uses,reverse_edges] using ed))
  have protect : ¬Uses R.reverse (B.f 4) (g.mate (B.f 4)) := by
    simpa only [Uses,reverse_edges] using pv.cutting_match_keeps_absent (m:=g.mate) g.invol
      (show b=g.mate d from (g.invol b).symm) (out 3)
      (show ¬Uses P.reverse (B.f 4) (g.mate (B.f 4)) by simpa only [Uses,reverse_edges] using off)
  have perm := reach_perm turn.reach
  have sv (v) := perm.mem_iff.trans (sup v)
  have all (t) : B.f t∈R.reverse := (sv _).mpr (fun eqv => B.external 1 t (hole.trans eqv.symm))
  have xout : ∃w∈R.reverse,∀t,w≠B.f t := by
    refine ⟨g.mate (B.f 0),(sv _).mpr ?_,B.external 0⟩
    intro eqv
    have same := (g.invol (B.f 0)).symm.trans ((congrArg g.mate (eqv.trans hole.symm)).trans (g.invol _))
    exact (by decide : (0:Fin 5)≠1) (B.f.injective same)
  have alloff (t : Fin 5) (sel : t=1 ∨ t=3 ∨ t=4) : ¬Uses R.reverse (B.f t) (g.mate (B.f t)) := by
    rcases sel with rfl|rfl|rfl
    · exact fun u => (sv _).mp (uses_mem_right u) hole
    · exact gone
    · exact protect
  obtain ⟨n,_,W,rot,ends⟩ := rim_center_exposed g B (perm.nodup_iff.mpr nd)
    (reach_path g.symm lg turn.reach) all xout alloff
  exact ⟨W,B.f 1,tailReach turn.reach rot.reach,ends,(B.adj 1 _).mpr (.inr (.inr hole.symm))⟩

/-- At *any* protected contact with the outside pivot, either repair is
possible, or at most two guarded rotations preserving that contacting end
produce the adverse cut with a long trapped opposite tail. The other
endpoint need not initially be outside the mate pentagon. -/
theorem contact_forces_trapped_tail [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {P : List α} {h z : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (sup : ∀v,v∈P ↔ v≠h) (hole : g.mate (B.f 1)=h) (guard : Guard g B P)
    (start : P.head?=some z) (out : ∀i,z≠B.f i) (near : e z (g.mate (B.f 3))=true)
    (fail : ¬TwoExchangeExposure e P h) :
    ∃ n≤2, ∃Q C F : List α, Safe g B P n Q ∧ Q=(C.reverse++farArc B)++F ∧
      C.head?=some (g.mate (B.f 3)) ∧ C.getLast?=some z ∧ F.head?=some (B.f 2) ∧
      ¬CanGrowRight e F ∧ (∀a∈g.tipBlocks F,a≠g.block (B.f 2) ∧ FourIn g F a) ∧
      (∃ i, ∃ w : (g.quotientGraph.induce (g.tipBlocks F)).Walk i i,w.IsCycle) ∧
      4*Nat.card (g.tipBlocks F)+2≤F.length ∧ 4*g.quotientGraph.girth+2≤F.length := by
  have noHead (t : Fin 5) : P.head?≠some (B.f t) := fun ht => out t (Option.some.inj (start.symm.trans ht))
  have norm : ∃n≤2,∃Q,Safe g B P n Q ∧ ThroughMate g B Q := by
    by_cases has : ∃ t,P.getLast?=some (B.f t)
    · obtain ⟨n,lim,Q,s,hit|form⟩ := normalize g B nd lg sup hole guard noHead has
      · exact (fail (exposed_now lg ⟨Q,B.f 1,s.run.rotations.reach,.inr hit,(B.adj 1 _).mpr (.inr (.inr hole.symm))⟩)).elim
      · exact ⟨n,lim,Q,s,form⟩
    · have nobody (t) : ¬IsEnd P (B.f t) := fun ep => ep.elim (noHead t) (fun lt => has ⟨t,lt⟩)
      have all (t) : B.f t∈P := (sup _).mpr (fun eqv => B.external 1 t (hole.trans eqv.symm))
      exact ⟨0,by decide,P,.start guard,nobody,no_end_shape g B nd lg sup all
        (fun u => (sup _).mp (uses_mem_right u) hole) guard.1 guard.2 nobody⟩
  obtain ⟨n,lim,Q,s,form⟩ := norm
  have run := s.run.rotations.reach
  have perm := reach_perm run
  have ndq := perm.nodup_iff.mpr nd
  have leg := reach_path g.symm lg run
  have su (v) := perm.mem_iff.trans (sup v)
  have first := s.run.head.trans start
  have bad := fun ok => fail (two_prepend run ok)
  rcases CubicTrap.PentagonFactor.used_oriented s.guard.2 with good|wrong
  · exact (bad (exposed_now leg (favorable_first g B ndq leg su hole first near out s.guard.1 good))).elim
  · obtain ⟨C,F,shape,ch,cl,fh,sz⟩ := adverse_cut g B ndq first form wrong
    have obs := adverse_tail_obstruction g simple B rfl hole ch cl near fh sz
      (shape ▸ ndq) (shape ▸ leg) (shape ▸ su) (shape ▸ bad)
    exact ⟨n,lim,Q,C,F,s,shape,ch,cl,fh,obs⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.contact_forces_trapped_tail
