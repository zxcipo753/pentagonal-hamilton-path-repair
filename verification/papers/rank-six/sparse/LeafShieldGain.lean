import EightExcluded
import ShieldArrivalStates

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.mark_mem CubicTrap.PentagonFactor.Hop CubicTrap.PentagonFactor.hop_data from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
variable {α ι : Type} {e : α → α → Bool}

/-- Entering the shield by adding a matching edge always witnesses three
resident partners.  The reverse of the physical crossing cannot leave by the
mandatory middle port, so the added port is one of the two linked sides. -/
theorem gain_into_shield_three (g : Frame α ι e) (H : Rim e g.mate)
    {A Q U : List α} {r z u : α} {i : Fin 5} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r)
    (off : g.block (H.f 0)≠g.block r) (full : ∀j,H.f j∈A)
    (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A)
    (run : ShieldRoot g (H.f i) A Q) (tip : Q.getLast?=some z)
    (gain : GainDeparture g Q U u) (dst : g.block (g.mate u)=g.block (H.f 0)) :
    ∃ C : Finset (Fin 5),3≤C.card ∧ ∀j∈C,g.mate (H.f j)∈A := by
  classical
  obtain ⟨V,quiet,cross,no⟩ := gain
  obtain ⟨_,arr,y,ty,by'⟩ := CubicTrap.PentagonFactor.hop_data outer law run tip
    (show CubicTrap.PentagonFactor.Hop g Q U u from ⟨V,quiet,cross⟩)
  obtain ⟨t,ht⟩ := CubicTrap.PentagonFactor.rim_surject g H (by'.trans dst)
  have endU : U.getLast?=some (H.f t) := ht.symm ▸ ty
  have reachV : Rooted e A V := run.ordinary.trans quiet.root
  have legalV := reach_path g.symm law reachV.reach
  obtain ⟨k,hk⟩ := CubicTrap.PentagonFactor.rim_surject g H dst
  have notMid : k ≠ -i := by
    rintro rfl
    exact shield_middle_no_cross g H far nd law root off full hole outer stuck arr endU
      (hk.symm ▸ cross.flip legalV)
  have usedU : Uses U (H.f k) (g.mate (H.f k)) := by
    rw [hk,g.invol]
    apply uses_symm
    rcases cross.kind with adds|⟨_,_,_,loss,_⟩
    · obtain ⟨_,_,_,eqv,_⟩ := adds
      apply (CubicTrap.PentagonFactor.mark_mem g _ _).mp
      rw [eqv]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
    · exfalso
      apply no
      apply (CubicTrap.PentagonFactor.mark_mem g _ _).mp
      rw [quiet.signature,loss,g.invol,show s(g.mate u,u)=s(u,g.mate u) from Sym2.eq_swap]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
  have resident (j) (h : Uses U (H.f j) (g.mate (H.f j))) : g.mate (H.f j)∈A :=
    (reach_perm arr.ordinary.reach).mem_iff.mp (uses_mem_right h)
  have n0 : k≠0 := fun h=>hole (h ▸ resident k usedU)
  have ni : k≠i := fun h=>outer (h ▸ resident k usedU)
  have allowed : ∀ a b : Fin 5, (a=2 ∨ a=3) → b≠0 → b≠a → b≠ -a → b=1 ∨ b=4 := by decide
  have side := allowed i k far n0 ni notMid
  obtain ⟨middle,pair,_⟩ := shield_arrival_signature g H far nd law root off full hole outer stuck arr endU
  have left : Uses U (H.f 1) (g.mate (H.f 1)) := by
    rcases side with rfl|rfl
    · exact usedU
    · exact pair.mpr usedU
  refine ⟨{1,4,-i},by rcases far with rfl|rfl <;> decide,?_⟩
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact resident _ left
  · exact resident _ (pair.mp left)
  · exact resident _ middle

theorem gain_into_shield_positive_weight [DecidableEq ι] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) (H : Rim e g.mate) {R Q U : List α} {r z u : α} {i : Fin 5}
    (far : i=2 ∨ i=3) (nd : (r::R).Nodup) (law : EdgeChain e (r::R))
    (off : g.block (H.f 0)≠g.block r) (full : ∀j,H.f j∈r::R)
    (hole : g.mate (H.f 0)∉r::R) (outer : g.mate (H.f i)∉r::R)
    (stuck : ¬UsableGrowth g (H.f i) (r::R)) (run : ShieldRoot g (H.f i) (r::R) Q)
    (tip : Q.getLast?=some z) (gain : GainDeparture g Q U u)
    (dst : g.block (g.mate u)=g.block (H.f 0)) (W : ι → ℕ)
    (v : tailOccupancy g R) (loc : g.block (H.f 0)=v.val)
    (weight : W v.val+2=((g.quotientGraph.induce (tailOccupancy g R)).neighborSet v).ncard+
       (if v.val=g.block (g.mate r) then 1 else 0)) : 1 ≤ W v.val := by
  obtain ⟨C,three,res⟩ := gain_into_shield_three g H far nd law rfl off full hole outer stuck run tip gain dst
  have bound := CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R r v H loc C res
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.gain_into_shield_positive_weight
