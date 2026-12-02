import FeedbackMeeting
import MeetingRepair

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private rim_blocks from PentFourLocal
open private rim_surject from PuncturedDensity
variable {α ι : Type} {e : α → α → Bool}

/-- Either tip enters a gate, or both tips meet in an intact pentagon with a
matching port facing the hole. A gate by itself has no completion promise. -/
def repairPair (g : Frame α ι e) (h : α) (D : Set ι) (i j : ι) : Prop :=
  i∈D ∨ j∈D ∨ ∃w : α,i=j ∧ g.block w=i ∧ i≠g.block h ∧ e (g.mate w) h=true

private theorem phase_gate_or_repair_of_meet [DecidableEq α] (g : Frame α ι e)
    {P : List α} {h f : α} (D : Set ι) (n : ℕ) (nd : P.Nodup) (leg : EdgeChain e P)
    (span : ∀v,v∈P ↔ v≠h) (safe : ¬Uses P f (g.mate f))
    (meets : ∀ (C : Rim e g.mate) (Q : List α) (i j t : Fin 5),
      Q.Nodup → EdgeChain e Q → (∀v,v∈Q ↔ v≠h) → (∀k,C.f k∈Q) →
      Q.head?=some (C.f i) → Q.getLast?=some (C.f j) → e (g.mate (C.f t)) h=true →
      ¬Uses Q f (g.mate f) → ∃Y, GuardedTurns e (fun Z => ¬Uses Z f (g.mate f)) Q Y ∧
        IsEnd Y (g.mate (C.f t)))
    (cert : phaseArrival g f (repairPair g h D) n P) :
    ∃Q z, GuardedTurns e (fun Z => ¬Uses Z f (g.mate f)) P Q ∧ IsEnd Q z ∧
      (g.block z∈D ∨ e z h=true) := by
  have symm : ∀i j,repairPair g h D i j → repairPair g h D j i := by
    rintro i j (yes|yes|⟨w,rfl,eqv,diff,edge⟩)
    · exact .inr (.inl yes)
    · exact .inl yes
    · exact .inr (.inr ⟨w,rfl,eqv,diff,edge⟩)
  obtain ⟨Q,trace,u,v,front,back,result⟩ := phase_arrival_trace g f _ symm n cert
  have perm:=reach_perm trace.reach
  have covered (z) : z∈Q ↔ z≠h := perm.mem_iff.trans (span z)
  rcases result with (gu|gv|⟨w,uv,wi,dh,see⟩)|⟨y,off,contact⟩
  · exact ⟨Q,u,trace,.inl front,.inl gu⟩
  · exact ⟨Q,v,trace,.inr back,.inl gv⟩
  · let C := frameRim g w
    have base : C.f 0=w := by simp [C,frameRim,CubicTrap.PentEscape.listing]
    have pin : g.block u=g.block (C.f 0) := wi.symm.trans (congrArg g.block base.symm)
    obtain ⟨i,ui⟩ := rim_surject g C pin
    obtain ⟨j,vj⟩ := rim_surject g C (uv.symm.trans pin)
    have present (t : Fin 5) : C.f t∈Q := (covered _).mpr (fun eqv =>
      dh (pin.trans ((rim_blocks g C t).symm.trans (congrArg g.block eqv))))
    have sf : ¬Uses Q f (g.mate f) := by
      cases trace with
      | refl => exact safe
      | tail _ step => exact step.2
    obtain ⟨Y,after,tip⟩ := meets C Q i j 0 (perm.nodup_iff.mpr nd) (reach_path g.symm leg trace.reach)
      covered present (ui ▸ front) (vj ▸ back) (base ▸ see) sf
    exact ⟨Y,_,trace.trans after,tip,.inr (base ▸ see)⟩
  · have yh : y=h := Classical.byContradiction (fun no => off ((covered y).mpr no))
    subst y
    rcases contact with a|b
    · exact ⟨Q,u,trace,.inl front,.inr a⟩
    · exact ⟨Q,v,trace,.inr back,.inr b⟩
/-- The surviving-pair test is sufficient for an actual protected approach
to a gate or to the hole on the original one-vertex-deficient path. -/
theorem quotient_gate_or_hole [Finite ι] [DecidableEq α] (g : Frame α ι e)
    (simple : g.simplePorts) {P : List α} {h f u v : α} (K D : Set ι) (n : ℕ)
    (hd : P.head?=some u) (tl : P.getLast?=some v) (nd : P.Nodup) (leg : EdgeChain e P)
    (long : 2≤P.length) (span : ∀x,x∈P ↔ x≠h) (safe : ¬Uses P f (g.mate f))
    (dense : ∀b,FourIn g P b → b∈K)
    (out : ¬survivesPhases g.quotientGraph K (repairPair g h D) n (g.block u) (g.block v)) :
    ∃Q z, GuardedTurns e (fun Z => ¬Uses Z f (g.mate f)) P Q ∧ IsEnd Q z ∧
      (g.block z∈D ∨ e z h=true) := by
  apply phase_gate_or_repair_of_meet g D n nd leg span safe
  · intro C Q i j t nq lq sq cov a b edge sQ
    obtain ⟨Y,_,_,_,r,hit⟩ := (MeetingRoutes.guarded_meeting g C nq lq sq cov a b edge sQ).2
    exact ⟨Y,r,hit⟩
  · exact alternating_arrival g simple f K _ n hd tl nd leg long safe dense out

/-- Without singleton gates the same test certifies the full repair using
only protected rotations before the hole is appended. -/
theorem quotient_forces_full_repair [Finite ι] [DecidableEq α] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) {P : List α} {h f u v : α} (K : Set ι) (n : ℕ)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (hd : P.head?=some u) (tl : P.getLast?=some v)
    (nd : P.Nodup) (leg : EdgeChain e P) (long : 2≤P.length) (span : ∀x,x∈P ↔ x≠h)
    (safe : ¬Uses P f (g.mate f)) (dense : ∀b,FourIn g P b → b∈K)
    (out : ¬survivesPhases g.quotientGraph K (repairPair g h ∅) n (g.block u) (g.block v)) :
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨Q,z,trace,tip,yes⟩ := quotient_gate_or_hole g simple K ∅ n hd tl nd leg long span safe dense out
  have edge : e z h=true := yes.resolve_left (by simp)
  exact TwoExchangeExposure.full G h rep nd span
    ⟨Q,Q,trace.reach,.refl _,⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm leg trace.reach,Q,z,.start,tip,edge⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.quotient_gate_or_hole
#print axioms CubicTrap.PentagonFactor.quotient_forces_full_repair
