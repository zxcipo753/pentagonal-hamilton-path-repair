import ShieldArrivalStates

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private matching accessible valid directions local_data from RankTwoTerminal
open private saturated_table from TricyclicRoutesMaximum
open private rim_reach_quiet from TricyclicRoutes
open private CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.pivot_adds from MateHolePorts
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentEscape.listing from PentEscapeFrame
variable {α ι : Type} {e : α → α → Bool}

/-- A matching-preserving run followed by a crossing of a previously unused matching edge. -/
def GainDeparture (g : Frame α ι e) (Q U : List α) (u : α) :=
  ∃ V, Quiet g Q V ∧ Cross g V U u ∧ ¬Uses Q u (g.mate u)

private theorem exposed_gain (g : Frame α ι e) {A Q V : List α} {f x : α}
    (nd : A.Nodup) (law : EdgeChain e A) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (run : ShieldRoot g f A V)
    (quiet : Quiet g Q V) (tip : V.getLast?=some x) (away : x≠f)
    (unused : ¬Uses V x (g.mate x)) : ∃U u, GainDeparture g Q U u := by
  have pm := reach_perm run.ordinary.reach
  have live : g.mate x∈A := by
    by_contra outside
    apply stuck ⟨V,x,g.mate x,run,tip,outside,(g.adj ..).mpr (.inl rfl),?_⟩
    intro eqv
    rcases Sym2.eq_iff.mp eqv with h|h
    · exact away h.1
    · exact absent (h.1 ▸ pm.mem_iff.mp (List.mem_of_getLast? tip))
  obtain ⟨y,U,pv⟩ := pivot_at tip (pm.mem_iff.mpr live)
    (fun h=>g.outside _ (congrArg g.block h)) ((g.adj ..).mpr (.inl rfl))
  have actual : x≠y := by
    intro he
    have edge := CubicTrap.SwitchGeometry.pivot_used pv
    rw [←he] at edge
    exact unused (uses_symm edge)
  have plus := CubicTrap.PentagonFactor.pivot_adds g (pm.nodup_iff.mpr nd)
    (reach_path g.symm law run.ordinary.reach) pv actual
  refine ⟨U,x,V,quiet,⟨pv.move,.inl plus⟩,?_⟩
  rw [←CubicTrap.PentagonFactor.mark_mem g,quiet.signature,CubicTrap.PentagonFactor.mark_mem]
  exact unused

/-- On an incomplete ordinary terminal pentagon a matching edge can be
added after matching-preserving rooted rotations. The conclusion includes
a terminal pentagon containing the hole. -/
theorem ordinary_nonsaturated_gain (g : Frame α ι e) {A Q : List α} {f h r z : α}
    (nd : A.Nodup) (law : EdgeChain e A) (absent : g.mate f∉A)
    (stuck : ¬UsableGrowth g f A) (root : A.head?=some r)
    (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z)
    (outside : g.block r≠g.block z) (away : g.block z≠g.block f)
    (noHole : h∉A) (coverage : ∀x,g.block x=g.block z → x≠h → x∈A)
    (missing : ∃x,g.block x=g.block z ∧ g.mate x∉A) :
    ∃U u, GainDeparture g Q U u := by
  classical
  have pm := reach_perm run.ordinary.reach
  have nq := pm.nodup_iff.mpr nd
  have lq := reach_path g.symm law run.ordinary.reach
  by_cases punctured : g.block z=g.block h
  · have hp := hole_terminal_ports g nq lq (run.ordinary.head.trans root) tip (punctured ▸ outside)
      punctured (fun mem=>noHole (pm.mem_iff.mp mem))
      (fun x xb xh=>pm.mem_iff.mpr (coverage x (xb.trans punctured.symm) xh))
      (fun sees=>stuck ⟨Q,z,h,run,tip,noHole,sees,same_block_unmarked g punctured⟩)
    exact exposed_gain g nd law absent stuck run .refl tip (fun he=>away (congrArg g.block he)) hp.2.1
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (j) : g.block (B.f j)=g.block z := (CubicTrap.PentagonFactor.rim_blocks g B j).trans
    (congrArg g.block zero)
  have full (j) : B.f j∈A := coverage _ (row j)
    (fun he=>punctured ((row j).symm.trans (congrArg g.block he)))
  have tz : Q.getLast?=some (B.f 0) := zero.symm ▸ tip
  have data := local_data g B nq lq (run.ordinary.head.trans root)
    (fun he=>outside (he.trans (row 0))) (fun j=>pm.mem_iff.mpr (full j)) tz
  let s := directions Q B
  have val : valid s 0 := ⟨(data 0).1 rfl,fun j=>⟨(data j).2.1,(data j).2.2.1⟩,fun j=>(data j).2.2.2.1⟩
  have existsTip : ∃j,accessible s 0 j ∧ ¬matching s 0 j := by
    by_contra! none
    have matched := saturated_table s 0 val none
    obtain ⟨x,bx,mx⟩ := missing
    obtain ⟨j,jx⟩ := CubicTrap.PentagonFactor.rim_surject g B (bx.trans (row 0).symm)
    exact mx (jx ▸ pm.mem_iff.mp (uses_mem_right ((data j).2.2.2.2.mp (matched j))))
  obtain ⟨j,acc,un⟩ := existsTip
  obtain ⟨V,rv,quiet,lt⟩ := rim_reach_quiet g B nq lq (fun hs=>absent (uses_mem_right hs)) run tz acc
  apply exposed_gain g nd law absent stuck rv quiet lt (fun he=>away ((row j).symm.trans (congrArg g.block he)))
  rw [←CubicTrap.PentagonFactor.mark_mem g,←quiet.signature,CubicTrap.PentagonFactor.mark_mem]
  exact fun use=>un ((data j).2.2.2.2.mpr use)

/-- At two trapped arrivals in the shield block, one matching signature
on that block is contained in the other. -/
theorem shield_arrivals_comparable (g : Frame α ι e) (H : Rim e g.mate)
    {A Q V : List α} {r : α} {i : Fin 5} {z y : α} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r) (off : g.block (H.f 0)≠g.block r)
    (full : ∀j,H.f j∈A) (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (rq : ShieldRoot g (H.f i) A Q) (rv : ShieldRoot g (H.f i) A V)
    (tq : Q.getLast?=some z) (tv : V.getLast?=some y) (bq : g.block z=g.block (H.f 0))
    (bv : g.block y=g.block (H.f 0)) :
    (∀x,g.block x=g.block (H.f 0) → Uses Q x (g.mate x) → Uses V x (g.mate x)) ∨
    (∀x,g.block x=g.block (H.f 0) → Uses V x (g.mate x) → Uses Q x (g.mate x)) := by
  classical
  have incl {Q V : List α} {z y : α}
      (rq : ShieldRoot g (H.f i) A Q) (rv : ShieldRoot g (H.f i) A V)
      (tq : Q.getLast?=some z) (tv : V.getLast?=some y) (bq : g.block z=g.block (H.f 0))
      (bv : g.block y=g.block (H.f 0))
      (side : Uses Q (H.f 1) (g.mate (H.f 1)) → Uses V (H.f 1) (g.mate (H.f 1))) :
      ∀x,g.block x=g.block (H.f 0) → Uses Q x (g.mate x) → Uses V x (g.mate x) := by
    obtain ⟨s,sz⟩ := CubicTrap.PentagonFactor.rim_surject g H bq
    obtain ⟨t,ty⟩ := CubicTrap.PentagonFactor.rim_surject g H bv
    have sq := shield_arrival_signature g H far nd law root off full hole outer stuck rq (sz.symm ▸ tq)
    have sv := shield_arrival_signature g H far nd law root off full hole outer stuck rv (ty.symm ▸ tv)
    intro x bx hx
    obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H bx
    have all : j=0 ∨ j=i ∨ j=(-i) ∨ j=1 ∨ j=4 := by
      rcases far with rfl|rfl <;> fin_cases j <;> decide
    rcases all with rfl|rfl|rfl|rfl|rfl
    · exact (hole ((reach_perm rq.ordinary.reach).mem_iff.mp (uses_mem_right hx))).elim
    · exact (outer ((reach_perm rq.ordinary.reach).mem_iff.mp (uses_mem_right hx))).elim
    · exact sv.1
    · exact side hx
    · exact sv.2.1.mp (side (sq.2.1.mpr hx))
  by_cases h : Uses Q (H.f 1) (g.mate (H.f 1))
  · exact .inr (incl rv rq tv tq bv bq (fun _=>h))
  · exact .inl (incl rq rv tq tv bq bv (fun hs=>(h hs).elim))

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.ordinary_nonsaturated_gain

#print axioms CubicTrap.PentagonFactor.ShieldPort.shield_arrivals_comparable
