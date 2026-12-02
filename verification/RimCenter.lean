import RimTipCases
import GenericFarTurn
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- A simple path using all five rim vertices and some vertex outside can
expose a prescribed port in at most one endpoint rotation if it omits the
external edges at that port and the two ports at rim distance two. -/
theorem rim_center_exposed (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : P.Chain' (fun v w => e v w=true)) (all : ∀t,B.f t∈P)
    (outside : ∃w∈P,∀t,w≠B.f t)
    (off : ∀t : Fin 5,(t=1 ∨ t=3 ∨ t=4) → ¬Uses P (B.f t) (g.mate (B.f t))) :
    ∃n≤1, ∃Q, Rotations e n P Q ∧ IsEnd Q (B.f 1) := by
  by_cases mid : IsEnd P (B.f 1)
  · exact ⟨0,by decide,P,.start,mid⟩
  obtain ⟨Q,step,ends⟩ := rim_one_far_turn g B nd leg all mid off (far_tip_dichotomy g B nd leg all outside mid off)
  exact ⟨1,by decide,Q,step,ends⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rim_center_exposed
