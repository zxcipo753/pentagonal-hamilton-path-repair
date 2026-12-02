import SeparatedPostTurn
import FirstContactObstruction

namespace CubicTrap.PentagonFactor.ShieldEndpoint
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape CrossedContacts

variable {α ι : Type} {e : α → α → Bool}

/-- A pole adjacent to the outer endpoint of the canonical far-port shield
permits at most two more theta rotations followed by an immediate budget-two
exchange exposing the mate of the hole. The conclusion includes the labelled
repair of the original input before the theta was attained. -/
theorem outer_neighbour_at_theta [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (H : Rim e g.mate) {h : α} {i : Fin 5}
    (center : g.mate (H.f 0)=h) (far : i=2 ∨ i=3) {P : List α} {b c : α} {S : Fin 3 → List α}
    (nd : P.Nodup) (leg : EdgeChain e P) (span : ∀x, x∈P ↔ x≠h)
    (safe : ¬Uses P (H.f i) (g.mate (H.f i)))
    (arrived : Reach (withoutEdge e (H.f i) (g.mate (H.f i))) P (layout b c S 0 1 2))
    (d : ContactData (withoutEdge e (H.f i) (g.mate (H.f i))) b c S)
    (adj : e b (g.mate (H.f i))=true ∨ e c (g.mate (H.f i))=true) :
    (∃n≤2, ∃Q, Rotations (withoutEdge e (H.f i) (g.mate (H.f i))) n (layout b c S 0 1 2) Q ∧
      IsEnd Q (g.mate (H.f i)) ∧ Direct e Q (H.f 0)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  obtain ⟨n,quick,Q,rot,tip⟩ := expose_any_pivot_neighbour g d ((reach_perm arrived).nodup_iff.mpr nd) adj
  have allTurns := tailReach arrived rot.reach
  have ordinary := CubicTrap.PentagonFactor.Reach.change_relation allTurns (fun _ _=>withoutEdge_le _ _ _)
  have pm := reach_perm ordinary
  have clear : ¬Uses Q (H.f i) (g.mate (H.f i)) := by
    cases shielded_trace safe allTurns with
    | refl => exact safe
    | tail _ step => exact step.2
  exact ⟨⟨n,quick,Q,rot,tip,outer_tip_repairs g H center far (pm.nodup_iff.mpr nd)
    (reach_path g.symm leg ordinary) (fun x=>pm.mem_iff.trans (span x)) clear tip⟩,
    reached_outer_completes G g rep H center far nd leg span safe allTurns tip⟩

end CubicTrap.PentagonFactor.ShieldEndpoint
#print axioms CubicTrap.PentagonFactor.ShieldEndpoint.outer_neighbour_at_theta
