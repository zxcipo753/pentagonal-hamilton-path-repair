import HaarStatic
import RotationCount

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.Alternating.first_uses CubicTrap.Alternating.peel_uses from LadderDegree
variable {α : Type} {e : α → α → Bool}

private theorem peel_away {u v x y : α} {t : List α} (h : Uses (u::v::t) x y)
    (nx : x≠u) (ny : y≠u) : Uses (v::t) x y := by
  rcases (CubicTrap.Alternating.peel_uses ..).mp h with (⟨h₁,_⟩|⟨_,h₂⟩)|keep
  · exact (nx h₁).elim
  · exact (ny h₂).elim
  · exact keep

private theorem follow_arc {P : List α} {y a b c m : α} (nd : P.Nodup)
    (hd : P.head?=some y) (fresh : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m) :
    ∃ R, P=y::a::b::c::m::R := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at fresh
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hd
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd).1).mp ya)
  have nd₁ := (List.nodup_cons.mp nd).2
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd₁).1).mp
      (peel_away ab (by tauto) (by tauto)))
  have nd₂ := (List.nodup_cons.mp nd₁).2
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd₂).1).mp
      (peel_away (peel_away bc (by tauto) (by tauto)) (by tauto) (by tauto)))
  have nd₃ := (List.nodup_cons.mp nd₂).2
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp
    ((CubicTrap.Alternating.first_uses (List.nodup_cons.mp nd₃).1).mp
      (peel_away (peel_away (peel_away cm (by tauto) (by tauto)) (by tauto) (by tauto)) (by tauto) (by tauto)))
  exact ⟨_,rfl⟩

private theorem front_arc {P : List α} {y a b c m : α} (nd : P.Nodup)
    (hd : P.head?=some y) (fresh : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m)
    (chord : e y m=true) : ∃ Q, Q.reverse∈rightMoves e P.reverse ∧
      edges Q + {s(c,m)}=edges P + {s(y,m)} := by
  obtain ⟨R,rfl⟩ := follow_arc nd hd fresh ya ab bc cm
  let Q := c::b::a::y::m::R
  refine ⟨Q,?_,?_⟩
  · rw [rightMoves,List.getLast?_reverse]
    change _ ∈ turnsFrom e y _
    apply turnsFrom_iff.mpr
    exact ⟨R.reverse,m,[c,b,a,y],by simp, chord,by simp [Q,List.append_assoc]⟩
  · simp only [Q,edges]
    rw [Sym2.eq_swap (a:=c) (b:=b),Sym2.eq_swap (a:=b) (b:=a),Sym2.eq_swap (a:=a) (b:=y)]
    simp only [add_left_comm,add_comm,add_assoc]

/-- If one end starts a used five-vertex arc and is adjacent to its fifth vertex,
one rotation removes precisely the last arc edge and inserts the closing chord. -/
theorem turn_five_arc {P : List α} {y a b c m : α} (nd : P.Nodup)
    (tip : IsEnd P y) (fresh : [y,a,b,c,m].Nodup)
    (ya : Uses P y a) (ab : Uses P a b) (bc : Uses P b c) (cm : Uses P c m)
    (chord : e y m=true) : ∃ Q, Rotations e 1 P Q ∧
      edges Q + {s(c,m)}=edges P + {s(y,m)} := by
  rcases tip with hd|tl
  · obtain ⟨Q,step,changeEdges⟩ := front_arc nd hd fresh ya ab bc cm chord
    exact ⟨Q,by simpa only [List.reverse_reverse] using (Rotations.left (.start : Rotations e 0 P P) step),changeEdges⟩
  · have flip {u v} (used : Uses P u v) : Uses P.reverse u v := by simpa only [Uses,reverse_edges] using used
    obtain ⟨Q,step,changeEdges⟩ := front_arc (List.nodup_reverse.mpr nd) (by simpa using tl) fresh
      (flip ya) (flip ab) (flip bc) (flip cm) chord
    exact ⟨Q.reverse,Rotations.right .start (by simpa using step),by simpa only [reverse_edges] using changeEdges⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.turn_five_arc
