import AdverseLocalGain
import TricyclicRoutes

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.chosen_hop CubicTrap.PentagonFactor.hop_data
  CubicTrap.PentagonFactor.hop_mark CubicTrap.PentagonFactor.Hop
  CubicTrap.PentagonFactor.shield_lift_missing CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open scoped Classical
variable {n : Nat} {α ι : Type} {e : α → α → Bool} (g : Frame α ι e)

theorem no_edge_reverse (n : Nat) (i j : Fin (n+3)) (h : i = j+1) (k : i+1=j) : False := by
  have hh : j+((1:Fin (n+3))+1)=j+0 := by rw [←add_assoc,←h,k,add_zero]
  have zero := add_left_cancel hh
  have vz := congrArg Fin.val zero
  simp [Fin.add_def,Fin.val_one, Nat.mod_eq_of_lt (show 2<n+3 by omega)] at vz

noncomputable def sideMask (port : Fin (n+3) → α) (Q : List α) : Fin (n+3) → Bool :=
  fun j=>decide (Uses Q (port j) (g.mate (port j)))

def Arrived (f : α) (A : List α) (b : Fin (n+3) → ι) (j : Fin (n+3)) (Q : List α) : Prop :=
  ShieldRoot g f A Q ∧ ∃z, Q.getLast?=some z ∧ g.block z=b j

def MaskAt (f : α) (A : List α) (b : Fin (n+3) → ι) (port : Fin (n+3) → α)
    (j : Fin (n+3)) (x : Fin (n+3) → Bool) : Prop := ∃Q, Arrived g f A b j Q ∧ sideMask g port Q=x

private theorem slot_injective {b : Fin (n+3) → ι} (inj : Function.Injective b)
    {port : Fin (n+3) → α} (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1)) :
    Function.Injective (fun j=>s(port j,g.mate (port j))) := by
  intro i j eqv
  rcases Sym2.eq_iff.mp eqv with h|h
  · exact inj ((src i).symm.trans ((congrArg g.block h.1).trans (src j)))
  · have one := inj ((src i).symm.trans ((congrArg g.block h.1).trans (dst j)))
    have two := inj ((dst i).symm.trans ((congrArg g.block h.2).trans (src j)))
    exact (no_edge_reverse n i j one two) |>.elim

private theorem chosen_side_mask {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    {b : Fin (n+3) → ι} (inj : Function.Injective b) (shield : g.block f=b 0)
    {port : Fin (n+3) → α} (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1))
    (pair : ∀j,j≠0 → ∀{i},i∈shieldBlocks g f A → g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    {j k l t : Fin (n+3)} {Q : List α} (off : j≠0) (arrival : Arrived g f A b j Q)
    (choose : ∀i,i=b (j-1) ∨ i=b (j+1) → i=b k ∨ i=b l)
    (edge : ∀u,g.block u=b j → g.block (g.mate u)=b k → s(port t,g.mate (port t))=s(u,g.mate u)) :
    let x := sideMask g port Q
    MaskAt g f A b port k (Function.update x t (!x t)) ∧
      (SparseTerminal g f A a (b j) → x t=false) := by
  classical
  intro x
  rcases arrival with ⟨run,z,tz,bz⟩
  have away : g.block z≠g.block f := fun h=>off (inj (bz.symm.trans (h.trans shield)))
  obtain ⟨u,U,y,hop,bu,du,rt,ty,by'⟩ :=
    CubicTrap.PentagonFactor.chosen_hop simple nd law long absent stuck run tz away
      (fun i hi adj=> choose i (pair j off hi (bz ▸ adj)))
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

/-- A nonshield cycle arrival has actual crossings on both sides. Each
crossing toggles just its side, and both sides are absent at a sparse arrival. -/
theorem physical_toggle_steps {f a : α} {A : List α}
    (simple : g.simplePorts) (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length)
    (absent : g.mate f∉A) (stuck : ¬UsableGrowth g f A) (root : A.head?=some a)
    (b : Fin (n+3) → ι) (inj : Function.Injective b) (shield : g.block f=b 0)
    (pair : ∀j,j≠0 → ∀{i},i∈shieldBlocks g f A → g.quotientGraph.Adj (b j) i → i=b (j-1) ∨ i=b (j+1))
    (port : Fin (n+3) → α) (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1)) :
    let At := MaskAt g f A b port
    ∀j x, At j x → j≠0 →
      At (j+1) (Function.update x j (!x j)) ∧
      At (j-1) (Function.update x (j-1) (!x (j-1))) ∧
      (SparseTerminal g f A a (b j) → x j=false ∧ x (j-1)=false) := by
  intro At j x ⟨Q,aq,mask⟩ off
  subst x
  have plus := chosen_side_mask g simple nd law long absent stuck root inj shield src dst pair
    (k:=j+1) (l:=j-1) (t:=j) off aq (fun _ h=>h.symm) (by
      intro u bu du
      rw [simple _ _ ((src j).trans bu.symm) ((dst j).trans du.symm)])
  have minus := chosen_side_mask g simple nd law long absent stuck root inj shield src dst pair
    (k:=j-1) (l:=j+1) (t:=j-1) off aq (fun _ h=>h) (by
      intro u bu du
      have eqv := simple (port (j-1)) (g.mate u) ((src _).trans du.symm) (by
        rw [g.invol,dst,sub_add_cancel,bu])
      rw [eqv,g.invol,Sym2.eq_swap])
  exact ⟨plus.1,minus.1,fun s=>⟨plus.2 s,minus.2 s⟩⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.physical_toggle_steps
