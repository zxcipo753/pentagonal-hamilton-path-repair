import FrontQuant

namespace CubicTrap.Alternating
open Posa
variable {α : Type} {e : α → α → Bool}

/-- A crossing edge suffices: from any given simple path occupying one side
of that edge, rotations expose a neighbour of an unvisited vertex. -/
theorem square_factor_extend (g : SquareSystem e) (p : List α)
    (nd : p.Nodup) (legal : p.Chain' (fun u v => e u v = true))
    (cut : ∃ x ∈ p, ∃ y ∉ p, e x y = true) :
    ∃ q z w, Reach e p q ∧ IsEnd q z ∧ w ∉ p ∧ e z w = true := by
  obtain ⟨q,z,w,_,_,steps,last,fresh,edge⟩ := square_factor_extend_bounded g p nd legal cut
  exact ⟨q,z,w,steps.reach,last,fresh,edge⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.square_factor_extend
