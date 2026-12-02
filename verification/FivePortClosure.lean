import CrossedTerminalExchange
import SeparatedPostTurn

namespace CubicTrap.PentagonFactor.PortApproach
open Alternating Posa PosaExchange SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.PortApproach.pivot_front
  CubicTrap.PentagonFactor.PortApproach.pivot_tail from CrossedTerminalExchange
open private CubicTrap.PentagonFactor.ShieldEndpoint.five_segment from SeparatedPostTurn
open private CubicTrap.PentagonFactor.forced_two from PentSaturation

variable {α ι : Type} {e : α → α → Bool}

/-- A successful test records the number of ordinary rotations up to closure. -/
def ClosesWithin (e : α → α → Bool) (k : Nat) (P : List α) : Prop :=
  ∃ n≤k, ∃ Q x z, Rotations e n P Q ∧ Q.head?=some x ∧ Q.getLast?=some z ∧ e x z=true

private theorem reverse_closure {P : List α} {k : Nat} (sym : ∀x y,e x y=true → e y x=true)
    (cl : ClosesWithin e k P.reverse) : ClosesWithin e k P := by
  obtain ⟨n,b,Q,x,z,run,head,last,edge⟩ := cl
  exact ⟨n,b,Q.reverse,z,x,by simpa using SwitchGeometry.reverse_run run,
    by simpa using last,by simpa using head,sym _ _ edge⟩

/-- The two unsigned chords meet the internal ports of a five-vertex arc.
Both orientations permit closure, in at most three ordinary rotations. -/
private theorem inner_port_chords {A C : List α} {d a c b w x z : α}
    (head : A.head?=some x) (tail : C.getLast?=some z)
    (p : A.getLast?=some d) (s : C.head?=some w)
    (sym : ∀x y,e x y=true → e y x=true)
    (rim : e d w=true) (mid : e c b=true)
    (chords : (e x a=true ∧ e z b=true) ∨ (e x b=true ∧ e z a=true)) :
    ClosesWithin e 3 (A++a::c::b::C) := by
  rcases chords with ⟨xa,zb⟩|⟨xb,za⟩
  · have l := CubicTrap.PentagonFactor.PortApproach.pivot_front A (c::b::C) a x d head p xa
    have r := CubicTrap.PentagonFactor.PortApproach.pivot_tail (A.reverse++[a,c]) C b z w tail s zb
    have r' : Rotations e 1 (A.reverse++a::c::b::C) (A.reverse++a::c::b::C.reverse) := by
      simpa [List.append_assoc] using r
    have hh : (A.reverse++a::c::b::C.reverse).head? = some d := by simp [List.head?_append,p]
    have tt : (A.reverse++a::c::b::C.reverse).getLast? = some w := by
      have ne : C.reverse≠[] := by
        intro h
        have hc : C = [] := by simpa using h
        simp [hc] at s
      rw [show A.reverse++a::c::b::C.reverse=(A.reverse++[a,c,b])++C.reverse by simp]
      simpa using (List.getLast?_append_of_ne_nil (A.reverse++[a,c,b]) ne).trans (show C.reverse.getLast?=some w by simpa using s)
    exact ⟨2,by decide,_,d,w,l.trans r',hh,tt,rim⟩
  · obtain ⟨t,_,hh,tt,_⟩ := crossed_terminals (B:=[c]) head tail p s (y:=c) rfl xb za mid
    exact ⟨3,by decide,_,w,d,t,hh,tt,sym _ _ rim⟩

theorem five_port_closure (sym : ∀x y,e x y=true → e y x=true)
    {P : List α} {d a c b w x z : α} (nd : P.Nodup)
    (distinct : [d,a,c,b,w].Nodup)
    (da : Uses P d a) (ac : Uses P a c) (cb : Uses P c b) (bw : Uses P b w)
    (mid : e c b=true) (rim : e d w=true)
    (hd : P.head?=some x) (tl : P.getLast?=some z) (xa : e x a=true) (zb : e z b=true) :
    ClosesWithin e 3 P := by
  obtain ⟨O,U,V,orientation,form⟩ := CubicTrap.PentagonFactor.ShieldEndpoint.five_segment nd distinct da ac cb bw
  let A := U++[d]
  let C := w::V
  have shape : O=A++a::c::b::C := by simpa [A,C] using form
  have l : A.getLast?=some d := by simp [A]
  have r : C.head?=some w := rfl
  have h0 : O.head?=A.head? := by rw [shape]; cases U <;> rfl
  have t0 : O.getLast?=C.getLast? := by
    rw [shape,show A++a::c::b::C=(A++[a,c,b])++C by simp]
    exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  rcases orientation with eqv|eqv
  · rw [←eqv,shape]
    exact inner_port_chords (h0.symm.trans ((congrArg List.head? eqv).trans hd)) (t0.symm.trans ((congrArg List.getLast? eqv).trans tl)) l r sym rim mid (.inl ⟨xa,zb⟩)
  · apply reverse_closure sym
    rw [←eqv,shape]
    exact inner_port_chords (h0.symm.trans ((congrArg List.head? eqv).trans (by simpa using tl))) (t0.symm.trans ((congrArg List.getLast? eqv).trans (by simpa using hd)))
      l r sym rim mid (.inr ⟨zb,xa⟩)

theorem fellow_tip_partners_close (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (legal : EdgeChain e P)
    (left : P.head?=some (g.mate (B.f 1))) (right : P.getLast?=some (g.mate (B.f 3)))
    (one : B.f 1∈P) (three : B.f 3∈P)
    (unusedLeft : ¬Uses P (B.f 1) (g.mate (B.f 1))) (unusedRight : ¬Uses P (B.f 3) (g.mate (B.f 3))) :
    ClosesWithin e 3 P := by
  have forced (j : Fin 5) (present : B.f j∈P) (absent : ¬Uses P (B.f j) (g.mate (B.f j))) :
      Uses P (B.f j) (B.f (j-1)) ∧ Uses P (B.f j) (B.f (j+1)) := by
    apply CubicTrap.PentagonFactor.forced_two nd present
    · rintro (hd|tl)
      · exact B.external 1 j (Option.some.inj (left.symm.trans hd))
      · exact B.external 3 j (Option.some.inj (right.symm.trans tl))
    · intro v hv
      rcases (B.adj j _).mp (uses_legal g.symm legal hv) with a|b|m
      · exact .inl a
      · exact .inr b
      · exact (absent (m ▸ hv)).elim
  obtain ⟨e10,e12⟩ := forced 1 one unusedLeft
  obtain ⟨e32,e34⟩ := forced 3 three unusedRight
  have distinct : [B.f 0,B.f 1,B.f 2,B.f 3,B.f 4].Nodup :=
    (show ([0,1,2,3,4] : List (Fin 5)).Nodup by decide).map B.f.injective
  exact five_port_closure g.symm nd distinct (uses_symm e10) e12 (uses_symm e32) e34
    ((B.adj 2 _).mpr (.inr (.inl rfl))) ((B.adj 0 _).mpr (.inl rfl)) left right
    (g.symm _ _ ((B.adj 1 _).mpr (.inr (.inr rfl)))) (g.symm _ _ ((B.adj 3 _).mpr (.inr (.inr rfl))))

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.fellow_tip_partners_close
