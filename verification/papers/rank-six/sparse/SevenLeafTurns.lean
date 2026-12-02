import InducedHexagon
import CyclePhysicalTurns
import CycleFlow

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.chosen_hop CubicTrap.PentagonFactor.hop_data
  CubicTrap.PentagonFactor.hop_mark CubicTrap.PentagonFactor.Hop
  CubicTrap.PentagonFactor.shield_lift_missing CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private slot_injective from CyclePhysicalTurns
open scoped Classical
variable {n : Nat} {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)

private theorem leaf_side_mask {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    {b : Fin (n+3) → ι} (inj : Function.Injective b) 
    {port : Fin (n+3) → α} (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1))
    {j k l t : Fin (n+3)} (ordinary : b j≠g.block f)
    (pair : ∀{i},i∈shieldBlocks g f A → g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    {Q : List α} (arrival : Arrived g f A b j Q)
    (choose : ∀i,i=b (j-1) ∨ i=b (j+1) → i=b k ∨ i=b l)
    (edge : ∀u,g.block u=b j → g.block (g.mate u)=b k → s(port t,g.mate (port t))=s(u,g.mate u)) :
    let x := sideMask g port Q
    MaskAt g f A b port k (Function.update x t (!x t)) ∧
      (SparseTerminal g f A a (b j) → x t=false) := by
  classical
  intro x
  rcases arrival with ⟨run,z,tz,bz⟩
  have away : g.block z≠g.block f := fun h=>ordinary (bz.symm.trans h)
  obtain ⟨u,U,y,hop,bu,du,rt,ty,by'⟩ :=
    CubicTrap.PentagonFactor.chosen_hop simple nd law long absent stuck run tz away
      (fun i hi adj=> choose i (pair hi (bz ▸ adj)))
  have eqv := edge u (bu.trans bz) du
  have fshow : ¬Uses Q u (g.mate u) → ¬Uses Q (port t) (g.mate (port t)) := by
    intro no h
    apply no
    change s(u,g.mate u)∈edges Q
    rw [←eqv]
    exact h
  constructor
  · refine ⟨U,⟨rt,y,ty,by'⟩,?_⟩
    funext i
    by_cases it : i=t
    · subst i
      have toggle := (CubicTrap.PentagonFactor.hop_mark hop).1 eqv
      simp [x,sideMask,toggle]
    · have neq : s(port i,g.mate (port i))≠s(u,g.mate u) :=
        fun h=>it (slot_injective g inj src dst (h.trans eqv.symm))
      have keep := (CubicTrap.PentagonFactor.hop_mark hop).2 neq
      simp [x,sideMask,it,keep]
  · intro sparse
    obtain ⟨V,quiet,cross⟩ := hop
    have rv := CubicTrap.PentagonFactor.shield_lift_missing absent (run.ordinary.trans quiet.root)
    have safe : ¬Uses A f (g.mate f) := fun h=>absent (uses_mem_right h)
    obtain ⟨_,_,_,_,no⟩ := sparse_cross_gain g nd law safe stuck root rv cross ((bu.trans bz).symm ▸ sparse)
    have nu : ¬Uses Q u (g.mate u) := by
      rw [← CubicTrap.PentagonFactor.mark_mem g,quiet.signature]
      exact no
    simp [x,sideMask,fshow nu]

/-- The five internal sites of an ordinary cycle with a branch at zero support both directed turns. -/
theorem leaf_physical_toggle_steps {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    (b : Fin 6 → ι) (inj : Function.Injective b) (ordinary : ∀j,b j≠g.block f)
    (pair : ∀j,j≠0 → ∀i∈shieldBlocks g f A,g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    (port : Fin 6 → α) (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1)) :
    let At := MaskAt (n:=3) g f A b port
    ∀j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)) ∧
      (SparseTerminal g f A a (b j) → x j=false ∧ x (j-1)=false) := by
  intro At j x ⟨Q,aq,mask⟩ off
  subst x
  have plus := leaf_side_mask (n:=3) g simple nd law long absent stuck root inj src dst (ordinary j)
    (fun {_} hi=>pair j off _ hi) (k:=j+1) (l:=j-1) (t:=j) aq (fun _ h=>h.symm) (by
      intro u bu du
      rw [simple _ _ ((src j).trans bu.symm) ((dst j).trans du.symm)])
  have minus := leaf_side_mask (n:=3) g simple nd law long absent stuck root inj src dst (ordinary j)
    (fun {_} hi=>pair j off _ hi) (k:=j-1) (l:=j+1) (t:=j-1) aq (fun _ h=>h) (by
      intro u bu du
      have eqv := simple (port (j-1)) (g.mate u) ((src _).trans du.symm) (by
        rw [g.invol,dst,sub_add_cancel,bu])
      rw [eqv,g.invol,Sym2.eq_swap])
  exact ⟨plus.1,minus.1,fun sp=>⟨plus.2 sp,minus.2 sp⟩⟩

/-- If the two edge slots at zero are absent at all arrivals to their respective
ordinary neighbours, a gain departing from zero must enter the shield leaf. -/
theorem leaf_gain_targets_shield {f : α} {A Q U : List α} {u z : α}
    (simple : g.simplePorts) (law : EdgeChain e A) (absent : g.mate f∉A)
    (run : ShieldRoot g f A Q) (tip : Q.getLast?=some z) (gain : GainDeparture g Q U u)
    (b : Fin 6 → ι) (port : Fin 6 → α) (src : ∀j,g.block (port j)=b j)
    (dst : ∀j,g.block (g.mate (port j))=b (j+1)) (loc : g.block z=b 0)
    (cases0 : ∀v∈shieldBlocks g f A,g.quotientGraph.Adj (b 0) v → v=b 5 ∨ v=b 1 ∨ v=g.block f)
    (missing1 : ∀x,MaskAt (n:=3) g f A b port 1 x → x 0=false)
    (missing5 : ∀x,MaskAt (n:=3) g f A b port 5 x → x 5=false) :
    g.block (g.mate u)=g.block f := by
  obtain ⟨V,quiet,cross,fresh⟩ := gain
  have hop : CubicTrap.PentagonFactor.Hop g Q U u := ⟨V,quiet,cross⟩
  obtain ⟨su,rr,y,ty,by'⟩ := CubicTrap.PentagonFactor.hop_data absent law run tip hop
  have used := (CubicTrap.PentagonFactor.hop_mark (x:=u) hop).1 rfl |>.mpr fresh
  have here := su.trans loc
  rcases cases0 _ ⟨U,y,rr,ty,by'⟩ ⟨u,here,rfl⟩ with back|front|leaf
  · have port5 : g.mate u=port 5 := simple _ _ (back.trans (src 5).symm) (by rw [g.invol,dst]; exact here)
    have marked : Uses U (port 5) (g.mate (port 5)) := by rw [←port5,g.invol]; exact uses_symm used
    have empty := missing5 _ ⟨U,⟨rr,y,ty,by'.trans back⟩,rfl⟩
    unfold sideMask at empty
    simp [marked] at empty
  · have port0 : u=port 0 := simple _ _ (here.trans (src 0).symm) (front.trans (dst 0).symm)
    have marked : Uses U (port 0) (g.mate (port 0)) := port0 ▸ used
    have empty := missing1 _ ⟨U,⟨rr,y,ty,by'.trans front⟩,rfl⟩
    unfold sideMask at empty
    simp [marked] at empty
  · exact leaf

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.leaf_physical_toggle_steps
#print axioms CubicTrap.PentagonFactor.CycleFlow.leaf_gain_targets_shield
