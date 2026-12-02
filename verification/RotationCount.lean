import ExchangeMain

/-! Rotation length and the edge budget of a rotation sequence. -/
namespace CubicTrap.Alternating
open Posa PosaExchange CubicTrap.SharpRepair
variable {α : Type} {e : α → α → Bool}

inductive Rotations (e : α → α → Bool) : ℕ → List α → List α → Prop where
  | start {p} : Rotations e 0 p p
  | right {n p r q} : Rotations e n p r → q ∈ rightMoves e r → Rotations e (n+1) p q
  | left {n p r q} : Rotations e n p r → q ∈ rightMoves e r.reverse →
      Rotations e (n+1) p q.reverse

theorem Rotations.reach {n p q} (h : Rotations e n p q) : Reach e p q := by
  induction h with
  | start => exact .start
  | right _ m ih => exact .right ih m
  | left _ m ih => exact .left ih m

theorem Rotations.trans {n m p q r} (h : Rotations e n p q) (g : Rotations e m q r) :
    Rotations e (n+m) p r := by
  induction g with
  | start => exact h
  | right _ step ih => exact .right (ih h) step
  | left _ step ih => exact .left (ih h) step

end CubicTrap.Alternating
