import SparseShieldCycle

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private bit_used from SparseShieldCycle
open private CubicTrap.PentagonFactor.Hop CubicTrap.PentagonFactor.hop_data from SquareRouteDisagreement
open scoped Classical
variable {α ι : Type} {e : α → α → Bool} {n : ℕ}

private theorem missing_of_gain (g : Frame α ι e) (simple : g.simplePorts) {f : α}
    {A Q : List α} (law : EdgeChain e A) (absent : g.mate f∉A)
    (b : Fin (n+3) → ι) (port : Fin (n+3) → α) (src : ∀j,g.block (port j)=b j)
    (dst : ∀j,g.block (g.mate (port j))=b (j+1)) {j : Fin (n+3)}
    (pair : ∀v∈shieldBlocks g f A,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    (arrival : Arrived g f A b j Q) (gain : ∃U u,GainDeparture g Q U u) :
    sideMask g port Q j=false ∨ sideMask g port Q (j-1)=false := by
  rcases arrival with ⟨run,z,tz,bz⟩
  obtain ⟨U,u,V,quiet,cross,no⟩ := gain
  have hop : CubicTrap.PentagonFactor.Hop g Q U u := ⟨V,quiet,cross⟩
  obtain ⟨bu,rt,y,ty,by'⟩ := CubicTrap.PentagonFactor.hop_data absent law run tz hop
  have member : g.block (g.mate u)∈shieldBlocks g f A := ⟨U,y,rt,ty,by'⟩
  have fromJ := bu.trans bz
  rcases pair _ member ⟨u,fromJ,rfl⟩ with back|front
  · right
    have eqv := simple (port (j-1)) (g.mate u) ((src _).trans back.symm) (by
      rw [g.invol,dst,sub_add_cancel,fromJ])
    have unused : ¬Uses Q (port (j-1)) (g.mate (port (j-1))) := by
      rw [eqv,g.invol]
      exact fun used=>no (uses_symm used)
    simp [sideMask,unused]
  · left
    have eqv := simple (port j) u ((src _).trans fromJ.symm) ((dst _).trans front.symm)
    simp [sideMask,eqv,no]

/-- If a nonshield cycle block has a partner outside the tail, at least
one of its two cycle-side matching edges is absent in every arrival. -/
theorem nonsaturation_misses_side (g : Frame α ι e) (simple : g.simplePorts)
    {A : List α} {f r h : α} (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A)
    (b : Fin (n+3) → ι) (port : Fin (n+3) → α)
    (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1))
    {j : Fin (n+3)} (away : b j≠g.block f) (outside : g.block r≠b j) (noHole : h∉A)
    (coverage : ∀v,g.block v=b j → v≠h → v∈A)
    (pair : ∀v∈shieldBlocks g f A,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    {x : Mask n} (atX : MaskAt g f A b port j x)
    (missing : ∃v,g.block v=b j ∧ g.mate v∉A) :
    x j=false ∨ x (j-1)=false := by
  obtain ⟨Q,Aq,rfl⟩ := atX
  obtain ⟨run,z,tip,bz⟩ := Aq
  have gain := ordinary_nonsaturated_gain g nd law absent stuck root run tip
    (fun eqv=>outside (eqv.trans bz)) (fun eqv=>away (bz.symm.trans eqv)) noHole
    (fun v bv=>coverage v (bv.trans bz)) (bz.symm ▸ missing)
  exact missing_of_gain g simple law absent b port src dst pair ⟨run,z,tip,bz⟩ gain

/-- Every pair of shield arrivals gives comparable two-bit traces on the
two incident cycle sides, including the reversed edge at the last slot. -/
theorem comparable_side_masks (g : Frame α ι e) (H : Rim e g.mate)
    {A : List α} {r : α} {i : Fin 5} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some r)
    (off : g.block (H.f 0)≠g.block r) (full : ∀j,H.f j∈A)
    (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (b : Fin (n+3) → ι) (port : Fin (n+3) → α)
    (shield : b 0=g.block (H.f 0)) (src : g.block (port 0)=b 0)
    (dst : g.block (g.mate (port (last n)))=b 0) :
    ∀u v, MaskAt g (H.f i) A b port 0 u → MaskAt g (H.f i) A b port 0 v →
      ((u 0=true → v 0=true) ∧ (u (last n)=true → v (last n)=true)) ∨
      ((v 0=true → u 0=true) ∧ (v (last n)=true → u (last n)=true)) := by
  rintro u v ⟨Q,⟨rq,z,tz,bz⟩,mq⟩ ⟨V,⟨rv,y,ty,by'⟩,mv⟩
  have incl {Q V : List α} {u v : Mask n} (mu : sideMask g port Q=u) (mv : sideMask g port V=v)
      (imp : ∀x,g.block x=g.block (H.f 0) → Uses Q x (g.mate x) → Uses V x (g.mate x)) :
      (u 0=true → v 0=true) ∧ (u (last n)=true → v (last n)=true) := by
    refine ⟨fun hu=>(bit_used g port mv 0).mpr (imp _ (src.trans shield) ((bit_used g port mu 0).mp hu)),?_⟩
    intro hu
    have seen : Uses Q (g.mate (port (last n))) (g.mate (g.mate (port (last n)))) := by
      rw [g.invol]
      exact uses_symm ((bit_used g port mu _).mp hu)
    have there := imp _ (dst.trans shield) seen
    rw [g.invol] at there
    exact (bit_used g port mv _).mpr (uses_symm there)
  exact (shield_arrivals_comparable g H far nd law root off full hole outer stuck rq rv tz ty
    (bz.trans shield) (by'.trans shield)).imp (incl mq mv) (incl mv mq)

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.nonsaturation_misses_side
#print axioms CubicTrap.PentagonFactor.CycleFlow.comparable_side_masks
