import ArcTurn
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.follow_arc from ArcTurn
open private CubicTrap.PentagonFactor.forced_two from PentSaturation

private theorem front_turn_exposes {α : Type} {e : α → α → Bool} {P : List α} {y a b c m : α}
    (nd : P.Nodup) (hd : P.head?=some y) (distinct : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m)
    (chord : e y m=true) : ∃ Q : List α, Q.reverse∈rightMoves e P.reverse ∧ Q.head?=some c := by
  obtain ⟨R,rfl⟩ := CubicTrap.HaarPentagon.follow_arc nd hd distinct ya ab bc cm
  let Q := c::b::a::y::m::R
  refine ⟨Q,?_,rfl⟩
  rw [rightMoves,List.getLast?_reverse]
  change _ ∈ turnsFrom e y _
  apply turnsFrom_iff.mpr
  exact ⟨R.reverse,m,[c,b,a,y],by simp,chord,by simp [Q,List.append_assoc]⟩

theorem arc_exposes {α : Type} {e : α → α → Bool} {P : List α} {y a b c m : α}
    (nd : P.Nodup) (tip : IsEnd P y) (distinct : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m)
    (chord : e y m=true) : ∃Q, Rotations e 1 P Q ∧ IsEnd Q c := by
  rcases tip with hd|tl
  · obtain ⟨Q,move,ex⟩ := front_turn_exposes nd hd distinct ya ab bc cm chord
    exact ⟨Q,by simpa only [List.reverse_reverse] using (Rotations.left (.start : Rotations e 0 P P) move),.inl ex⟩
  · have flip {u v} (used : Uses P u v) : Uses P.reverse u v := by simpa only [Uses,reverse_edges] using used
    obtain ⟨Q,move,ex⟩ := front_turn_exposes (List.nodup_reverse.mpr nd) (by simpa using tl) distinct
      (flip ya) (flip ab) (flip bc) (flip cm) chord
    exact ⟨Q.reverse,Rotations.right .start (by simpa using move),.inr (by simpa using ex)⟩


/-- In a full pentagon, suppose ports 1, 3 and 4 do not use their matching
edges. If port 1 is internal and exactly one of ports 3 and 4 is an end,
a single two-ended rotation exposes port 1. -/
theorem rim_one_far_turn {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)
    (B : Rim e g.mate) {P : List α} (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true))
    (present : ∀ t, B.f t∈P) (mid : ¬IsEnd P (B.f 1))
    (off : ∀ t, (t=1 ∨ t=3 ∨ t=4) → ¬Uses P (B.f t) (g.mate (B.f t)))
    (far : (IsEnd P (B.f 3) ∧ ¬IsEnd P (B.f 4)) ∨ (IsEnd P (B.f 4) ∧ ¬IsEnd P (B.f 3))) :
    ∃ Q, Rotations e 1 P Q ∧ IsEnd Q (B.f 1) := by
  let v := B.f
  have inj : Function.Injective v := B.f.injective
  have sides {t : Fin 5} (c : t=1 ∨ t=3 ∨ t=4) (nt : ¬IsEnd P (v t)) :
      Uses P (v t) (v (t+1)) ∧ Uses P (v t) (v (t-1)) := by
    apply CubicTrap.PentagonFactor.forced_two nd (present t) nt
    intro x used
    rcases (B.adj t x).mp (uses_legal g.symm lg used) with h|h|h
    · exact .inr h
    · exact .inl h
    · exact (off t c (h ▸ used)).elim
  rcases far with ⟨tip,away⟩|⟨tip,away⟩
  · have four := sides (t:=4) (by decide) away
    have one := sides (t:=1) (by decide) mid
    have distinct : [v 3,v 4,v 0,v 1,v 2].Nodup := List.Nodup.map inj (by decide : ([3,4,0,1,2] : List (Fin 5)).Nodup)
    obtain ⟨Q,move,hit⟩ := arc_exposes nd tip distinct (uses_symm four.2) four.1 (uses_symm one.2) one.1
      ((B.adj 3 _).mpr (.inl rfl))
    exact ⟨Q,move,hit⟩
  · have three := sides (t:=3) (by decide) away
    have one := sides (t:=1) (by decide) mid
    have distinct : [v 4,v 3,v 2,v 1,v 0].Nodup := List.Nodup.map inj (by decide : ([4,3,2,1,0] : List (Fin 5)).Nodup)
    obtain ⟨Q,move,hit⟩ := arc_exposes nd tip distinct (uses_symm three.1) three.2 (uses_symm one.1) one.2
      ((B.adj 4 _).mpr (.inr (.inl rfl)))
    exact ⟨Q,move,hit⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rim_one_far_turn
