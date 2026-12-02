import PentagonRun
import HexagonDegreeEquality

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open scoped Classical
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
variable {α ι : Type} {e : α → α → Bool}

/-- Two resident but unused spokes exhaust the slack of a degree-four
pentagon. Between two outside endpoints its five vertices form one rim run. -/
theorem two_absent_spokes_force_rim_run [DecidableEq α] [DecidableEq ι] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) (root : α) (R : List α) (v : tailOccupancy g R)
    (B : Rim e g.mate) (loc : g.block (B.f 0)=v.val)
    (small : ((g.quotientGraph.induce (tailOccupancy g R)).neighborSet v).ncard+
      (if v.val=g.block (g.mate root) then 1 else 0)≤4)
    (Q : List α) (nd : Q.Nodup) (law : EdgeChain e Q) (supp : ∀z∈Q,z∈root::R)
    (full : ∀j,B.f j∈Q) {a t : α} (first : Q.head?=some a) (last : Q.getLast?=some t)
    (otherL : g.block a≠v.val) (otherR : g.block t≠v.val)
    {x y : α} (bx : g.block x=v.val) (by' : g.block y=v.val) (ne : x≠y)
    (rx : g.mate x∈root::R) (ry : g.mate y∈root::R)
    (noX : ¬Uses Q x (g.mate x)) (noY : ¬Uses Q y (g.mate y)) :
    ∃ L T j, Q=L++([j,j+1,j+2,j+3,j+4].map B.f)++T ∨
      Q=L++([j,j-1,j-2,j-3,j-4].map B.f)++T := by
  classical
  obtain ⟨u,rfl⟩:=CubicTrap.PentagonFactor.rim_surject g B (bx.trans loc.symm)
  obtain ⟨w,rfl⟩:=CubicTrap.PentagonFactor.rim_surject g B (by'.trans loc.symm)
  have uw : u≠w := fun h=>ne (congrArg B.f h)
  let resident := Finset.univ.filter (fun j=>g.mate (B.f j)∈root::R)
  let usable := (resident.erase u).erase w
  have cnt := (CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R root v B loc resident
    (fun j h=>(Finset.mem_filter.mp h).2)).trans small
  have inU : u∈resident := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rx⟩
  have inW : w∈resident.erase u := Finset.mem_erase.mpr ⟨uw.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ry⟩⟩
  have lo : usable.card≤2 := by
    rw [show usable=(resident.erase u).erase w from rfl,Finset.card_erase_of_mem inW,Finset.card_erase_of_mem inU]
    omega
  apply single_interval_full_rim g B Q nd law full
  apply two_used_ports_single_interval g B Q usable nd law first last (fun h=>otherL (h.trans loc))
    (fun h=>otherR (h.trans loc)) lo
  intro j hj
  have incl : j∈resident := Finset.mem_filter.mpr ⟨Finset.mem_univ j,supp _ (uses_mem_right hj)⟩
  exact Finset.mem_erase.mpr ⟨fun eqv=>noY (eqv ▸ hj),Finset.mem_erase.mpr ⟨fun eqv=>noX (eqv ▸ hj),incl⟩⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.two_absent_spokes_force_rim_run
