import PentReach
import PentagonPlateau

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating
variable {α ι : Type} {e : α → α → Bool}

/-- A rooted rotation sequence preserving the exact inter-pentagon edge set. -/
abbrev Quiet (g : Frame α ι e) :=
  Relation.ReflTransGen (fun r t : List α =>
    t ∈ rightMoves e r ∧ matchingEdges g.mate r = matchingEdges g.mate t)

theorem Quiet.root {g : Frame α ι e} {p q} (h : Quiet g p q) : Rooted e p q := by
  induction h with
  | refl => exact .refl
  | tail _ m ih => exact ih.tail m.1

theorem Quiet.signature {g : Frame α ι e} {p q} (h : Quiet g p q) :
    matchingEdges g.mate p = matchingEdges g.mate q := by
  induction h with
  | refl => rfl
  | tail _ m ih => exact ih.trans m.2

theorem Quiet.block (g : Frame α ι e) {p q}
    (lp : p.Chain' (fun x y => e x y=true)) (h : Quiet g p q) :
    p.getLast?.map g.block = q.getLast?.map g.block := by
  induction h with
  | refl => rfl
  | tail prev move ih =>
    have chain := reach_path g.symm lp (Quiet.root prev).reach
    exact ih.trans (neutral_right g chain move.1 (by
      rw [←matching_card,←matching_card,move.2])).2.2

end CubicTrap.PentagonFactor
