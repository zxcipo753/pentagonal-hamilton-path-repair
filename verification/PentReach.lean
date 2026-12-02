import PentEscape

namespace CubicTrap.PentagonFactor
open Posa Alternating PosaExchange

variable {α : Type} {e : α → α → Bool}

/-- Right-end rotations, always keeping the first vertex fixed. -/
abbrev Rooted (e : α → α → Bool) := Relation.ReflTransGen (fun p q : List α => q ∈ rightMoves e p)

theorem Rooted.reach {p q} (h : Rooted e p q) : Reach e p q := by
  induction h with
  | refl => exact .start
  | tail _ m ih => exact .right ih m

theorem Rooted.head {p q} (h : Rooted e p q) : q.head? = p.head? := by
  induction h with
  | refl => rfl
  | @tail u v _ m ih =>
    cases hz : u.getLast? with
    | none => simp [rightMoves,hz] at m
    | some z =>
      rw [rightMoves,hz] at m
      obtain ⟨l,x,t,rfl,_,rfl⟩ := turnsFrom_iff.mp m
      rw [←ih]; cases l <;> rfl

theorem rooted_run {m : α → α} {k n p q} (h : PentEscape.RightRun e m k n p q) :
    Rooted e p q := by
  induction h with
  | start => exact .refl
  | step _ mv _ ih => exact ih.tail mv

/-- Some right-rotation ordering exposes an unvisited vertex at its moving end. -/
def CanGrowRight (e : α → α → Bool) (p : List α) : Prop :=
  ∃ q z x, Rooted e p q ∧ q.getLast? = some z ∧ x ∉ p ∧ e z x = true

end CubicTrap.PentagonFactor
