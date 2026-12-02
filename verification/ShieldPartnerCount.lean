import AdverseLocalGain

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
variable {α ι : Type} {e : α → α → Bool}

/-- Disagreement on any mark of the protected block certifies three distinct
resident matching partners in that block. -/
theorem shield_three_from_disagreement (g : Frame α ι e) (H : Rim e g.mate)
    {A Q V : List α} {r : α} {i : Fin 5} {z y x : α} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r) (off : g.block (H.f 0)≠g.block r)
    (full : ∀j,H.f j∈A) (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (rq : ShieldRoot g (H.f i) A Q) (rv : ShieldRoot g (H.f i) A V)
    (tq : Q.getLast?=some z) (tv : V.getLast?=some y) (bq : g.block z=g.block (H.f 0))
    (bv : g.block y=g.block (H.f 0)) (bx : g.block x=g.block (H.f 0))
    (diff : Uses Q x (g.mate x) ↔ ¬Uses V x (g.mate x)) :
    ∃C : Finset (Fin 5), 3≤C.card ∧ ∀j∈C,g.mate (H.f j)∈A := by
  classical
  obtain ⟨s,sz⟩ := CubicTrap.PentagonFactor.rim_surject g H bq
  obtain ⟨t,ty⟩ := CubicTrap.PentagonFactor.rim_surject g H bv
  have sq := shield_arrival_signature g H far nd law root off full hole outer stuck rq (sz.symm ▸ tq)
  have sv := shield_arrival_signature g H far nd law root off full hole outer stuck rv (ty.symm ▸ tv)
  have imQ (j) (use : Uses Q (H.f j) (g.mate (H.f j))) : g.mate (H.f j)∈A :=
    (reach_perm rq.ordinary.reach).mem_iff.mp (uses_mem_right use)
  have imV (j) (use : Uses V (H.f j) (g.mate (H.f j))) : g.mate (H.f j)∈A :=
    (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem_right use)
  have side : Uses Q (H.f 1) (g.mate (H.f 1)) ∨ Uses V (H.f 1) (g.mate (H.f 1)) := by
    by_contra! no
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H bx
    have equal : Uses Q (H.f j) (g.mate (H.f j)) ↔ Uses V (H.f j) (g.mate (H.f j)) := by
      have all : j=0 ∨ j=i ∨ j=(-i) ∨ j=1 ∨ j=4 := by
        rcases far with rfl|rfl <;> fin_cases j <;> decide
      rcases all with rfl|rfl|rfl|rfl|rfl
      · exact ⟨fun h=>(hole (imQ _ h)).elim,fun h=>(hole (imV _ h)).elim⟩
      · exact ⟨fun h=>(outer (imQ _ h)).elim,fun h=>(outer (imV _ h)).elim⟩
      · exact ⟨fun _=>sv.1,fun _=>sq.1⟩
      · exact ⟨fun h=>(no.1 h).elim,fun h=>(no.2 h).elim⟩
      · exact ⟨fun h=>(no.1 (sq.2.1.mpr h)).elim,fun h=>(no.2 (sv.2.1.mpr h)).elim⟩
    tauto
  let C : Finset (Fin 5) := {1,4,-i}
  have ct : 3≤C.card := by rcases far with rfl|rfl <;> decide
  refine ⟨C,ct,?_⟩
  intro j hj
  have mem : j=1 ∨ j=4 ∨ j=(-i) := by simpa [C] using hj
  rcases mem with rfl|rfl|rfl
  · exact side.elim (imQ _) (imV _)
  · exact side.elim (fun e=>imQ _ (sq.2.1.mp e)) (fun e=>imV _ (sv.2.1.mp e))
  · exact imQ _ sq.1

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.shield_three_from_disagreement
