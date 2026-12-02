import TricyclicRoutesMaximum

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private matching accessible valid adjacent successor incoming outgoing directions local_data clockwise counter next_after from RankTwoTerminal
open private CubicTrap.PentEscape.Next from PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private rim_reach_quiet from TricyclicRoutes
variable {α ι : Type} {e : α → α → Bool}

private def accepts (s : Fin 5 → Fin 3) (t i : Fin 5) : Bool :=
  decide (i=2 ∨ i=3) && decide (valid s t) && !decide (matching s t 0) &&
    !decide (matching s t i) && !decide (accessible s t 0)

private def classifies (s : Fin 5 → Fin 3) (t i : Fin 5) : Bool :=
  decide (matching s t (-i)) && decide (matching s t 1 ↔ matching s t 4) && decide (accessible s t i) &&
    decide ((i=2 → t=2 ∨ t=4) ∧ (i=3 → t=3 ∨ t=1)) &&
    decide (s (-i)=1 ∨ s ((-i)-1)=2)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem table : ∀ (s : Fin 5 → Fin 3) (t i : Fin 5), accepts s t i=true → classifies s t i=true := by decide +kernel

private theorem shield_states (s : Fin 5 → Fin 3) (t i : Fin 5) (fi : i=2 ∨ i=3)
    (v : valid s t) (m : ¬matching s t 0) (n : ¬matching s t i) (a : ¬accessible s t 0) :
    matching s t (-i) ∧ (matching s t 1 ↔ matching s t 4) ∧ accessible s t i ∧
    ((i=2 → t=2 ∨ t=4) ∧ (i=3 → t=3 ∨ t=1)) ∧
    ((s (-i)=1) ∨ (s ((-i)-1)=2)) := by
  have ok := table s t i (by simp [accepts,fi,v,m,n,a])
  simpa only [classifies,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok

/-- Every trapped arrival at the shield block shares a matching edge and can expose
the shield port by a matching-preserving rotation. The two side matches change together. -/
theorem shield_arrival_signature (g : Frame α ι e) (H : Rim e g.mate)
    {A Q : List α} {r : α} {i t : Fin 5} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r) (off : g.block (H.f 0)≠g.block r)
    (full : ∀j,H.f j∈A) (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (arr : ShieldRoot g (H.f i) A Q)
    (tip : Q.getLast?=some (H.f t)) :
    Uses Q (H.f (-i)) (g.mate (H.f (-i))) ∧
    (Uses Q (H.f 1) (g.mate (H.f 1)) ↔ Uses Q (H.f 4) (g.mate (H.f 4))) ∧
    (∃V,ShieldRoot g (H.f i) A V ∧ Quiet g Q V ∧ V.getLast?=some (H.f i)) ∧
    ((i=2 → t=2 ∨ t=4) ∧ (i=3 → t=3 ∨ t=1)) ∧
    (directions Q H (-i)=1 ∨ directions Q H ((-i)-1)=2) := by
  let s := directions Q H
  have perm := reach_perm arr.ordinary.reach
  have nq := perm.nodup_iff.mpr nd
  have legal := reach_path g.symm law arr.ordinary.reach
  have data := local_data g H nq legal (arr.ordinary.head.trans root) off.symm
    (fun j=>perm.mem_iff.mpr (full j)) tip
  have val : valid s t := ⟨(data t).1 rfl,fun j=>⟨(data j).2.1,(data j).2.2.1⟩,fun j=>(data j).2.2.2.1⟩
  have use (j) : matching s t j ↔ Uses Q (H.f j) (g.mate (H.f j)) := (data j).2.2.2.2
  have safe : ¬ Uses A (H.f i) (g.mate (H.f i)) := fun u=>outer (uses_mem_right u)
  have no (j) (missing : g.mate (H.f j)∉A) : ¬ matching s t j :=
    fun h=>missing (perm.mem_iff.mp (uses_mem_right ((use _).mp h)))
  have shieldNe : (0:Fin 5)≠i := by rcases far with rfl|rfl <;> decide
  have noTip : ¬accessible s t 0 := by
    intro h
    obtain ⟨V,rv,_,tv⟩ := rim_reach_quiet g H nq legal safe arr tip h
    apply stuck
    refine ⟨V,H.f 0,g.mate (H.f 0),rv,tv,hole,(g.adj ..).mpr (.inl rfl),?_⟩
    intro same
    rcases Sym2.eq_iff.mp same with h|h
    · exact shieldNe (H.f.injective h.1)
    · exact outer (h.1 ▸ full 0)
  obtain ⟨mid,side,reach,ends,face⟩ := shield_states s t i far val (no _ hole) (no _ outer) noTip
  exact ⟨(use _).mp mid,(use _).symm.trans (side.trans (use _)),
    rim_reach_quiet g H nq legal safe arr tip reach,ends,face⟩

/-- The middle surviving matching edge can never be crossed on departing the shield block. -/
theorem shield_middle_no_cross (g : Frame α ι e) (H : Rim e g.mate)
    {A Q U : List α} {r : α} {i t : Fin 5} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r) (off : g.block (H.f 0)≠g.block r)
    (full : ∀j,H.f j∈A) (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (arr : ShieldRoot g (H.f i) A Q)
    (tip : Q.getLast?=some (H.f t)) : ¬Cross g Q U (H.f (-i)) := by
  obtain ⟨_,_,_,ends,faces⟩ := shield_arrival_signature g H far nd law root off full hole outer stuck arr tip
  have nq := (reach_perm arr.ordinary.reach).nodup_iff.mpr nd
  have legal := reach_path g.symm law arr.ordinary.reach
  intro cross
  rcases cross.kind with ⟨_,pv,_⟩|⟨_,pv,_⟩
  · have eqv : t=-i := H.f.injective (Option.some.inj (tip.symm.trans pv.1))
    subst t
    rcases far with rfl|rfl
    · have h := ends.1 rfl; revert h; decide
    · have h := ends.2 rfl; revert h; decide
  · have lu := reach_path g.symm legal (.right .start cross.move)
    obtain ⟨_,_,L,R,form,_⟩ := pv.inverse g.symm lu
    rw [g.invol] at form
    have impossible (j) (step : CubicTrap.PentEscape.Next Q (H.f (-i)) (H.f j)) : False := by
      have a := (next_after (form ▸ nq)).mp (form ▸ step)
      have same : g.mate (H.f (-i))=H.f j := Option.some.inj a
      exact g.outside (H.f (-i)) ((congrArg g.block same).trans
        ((CubicTrap.PentagonFactor.rim_blocks g H j).trans (CubicTrap.PentagonFactor.rim_blocks g H (-i)).symm))
    rcases faces with a|a
    · exact impossible _ ((clockwise _ _ _).mp a)
    · apply impossible ((-i)-1)
      simpa using (counter _ nq _ _).mp a

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.shield_arrival_signature
