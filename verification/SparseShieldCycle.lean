import CycleFlow
import CyclePhysicalTurns
import AdverseStrictTail

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private one_away last_ne_zero from CycleFlow
variable {α ι : Type} {e : α → α → Bool} {n : ℕ}

private theorem bit_used (g : Frame α ι e) (port : Fin (n+3) → α) {Q : List α} {x : Mask n}
    (mask : sideMask g port Q=x) (j : Fin (n+3)) :
    x j=true ↔ Uses Q (port j) (g.mate (port j)) := by simp [←mask,sideMask]

/-- A cycle with sparse shield neighbours cannot support a trapped shield.
The ordinary cycle vertices have no additional neighbours among attained
blocks. Other attained branches may be incident to the shield itself. -/
theorem sparse_neighbours_force_growth (g : Frame α ι e) (simple : g.simplePorts)
    (H : Rim e g.mate) {A : List α} {r : α} {i : Fin 5} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (long : 2≤A.length) (root : A.head?=some r)
    (off : g.block (H.f 0)≠g.block r) (full : ∀j,H.f j∈A)
    (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (b : Fin (n+3) → ι) (inj : Function.Injective b) (shield : b 0=g.block (H.f i))
    (along : ∀j,g.quotientGraph.Adj (b j) (b (j+1)))
    (pair : ∀j,j≠0 → ∀v∈shieldBlocks g (H.f i) A,
      g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    (start : b 1∈shieldBlocks g (H.f i) A)
    (thin1 : SparseTerminal g (H.f i) A r (b 1))
    (thinLast : SparseTerminal g (H.f i) A r (b (last n))) : UsableGrowth g (H.f i) A := by
  classical
  by_contra stuck
  choose port src dst using along
  let At := MaskAt g (H.f i) A b port
  obtain ⟨Q,z,run,tip,loc⟩ := start
  have initial : ∃x,At 1 x := ⟨_,Q,⟨run,z,tip,loc⟩,rfl⟩
  have turns := physical_toggle_steps g simple nd law long outer stuck root b inj shield.symm
    (fun j h {_} mem=>pair j h _ mem) port src dst
  have step : ∀ j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)) :=
    fun j x reached away=>⟨(turns j x reached away).1,(turns j x reached away).2.1⟩
  obtain ⟨u,v,⟨U,⟨ru,a,ta,ba⟩,mu⟩,⟨V,⟨rv,c,tc,bc⟩,mv⟩,u0,uL,v0,vL⟩ :=
    opposite_last_arrivals At step (fun x hit=>((turns _ x hit (last_ne_zero n)).2.2 thinLast).1)
      (fun x hit=>by simpa using ((turns 1 x hit (one_away n)).2.2 thin1).2) initial
  have F := shield.trans (CubicTrap.PentagonFactor.rim_blocks g H i)
  obtain left|right := shield_arrivals_comparable g H far nd law root off full hole outer stuck
    ru rv ta tc (ba.trans F) (bc.trans F)
  · have imp := left _ ((src 0).trans F) ((bit_used g port mu 0).mp u0)
    have impossible := (bit_used g port mv 0).mpr imp
    simp [v0] at impossible
  · have seen : Uses V (g.mate (port (last n))) (g.mate (g.mate (port (last n)))) := by
      rw [g.invol]
      exact uses_symm ((bit_used g port mv _).mp vL)
    have atF : g.block (g.mate (port (last n)))=g.block (H.f 0) := by
      rw [dst,show last n+1=0 from Fin.last_add_one _,F]
    have imp := right _ atF seen
    rw [g.invol] at imp
    have impossible := (bit_used g port mu _).mpr (uses_symm imp)
    simp [uL] at impossible

/-- Every reverse-normal path with such a cycle repairs under the full rule,
for every finite simple pentagon quotient. The strict-tail rank is unrestricted. -/
theorem sparse_shield_cycle_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ∀ b : Fin (n+3) → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    b 0∈S → b 1∈S → SparseTerminal g (H.f i) T (D.f 4) (b 1) →
    SparseTerminal g (H.f i) T (D.f 4) (b (last n)) →
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
  classical
  intro P T S nd law span safe b inj shield along pair hit0 hit1 thin1 thinLast
  by_contra bad
  obtain ⟨stuck,whole,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head lastK nz nd law span safe bad
  have F : g.block (H.f i)∈S := shield ▸ hit0
  have form : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
  have tn := (List.nodup_append.mp (form.symm ▸ nd)).2.1
  have tl := (List.chain'_append.mp (form.symm ▸ law)).2.1
  have long : 2≤T.length := Nat.succ_le_succ (List.length_pos_iff.mpr nz)
  have absent : g.mate (H.f i)∉T := by
    rw [outer]
    exact (List.nodup_append.mp (form.symm ▸ nd)).2.2 (by simp)
  have row (j : Fin 5) : g.block (H.f j)=g.block (H.f 0) := CubicTrap.PentagonFactor.rim_blocks g H j
  have off : g.block (H.f 0)≠g.block (D.f 4) := fun eqv=>
    (whole _ F).1 (((row i).trans eqv).trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
  have full (j : Fin 5) : H.f j∈T := by
    apply List.mem_cons_of_mem
    apply (whole _ F).2 _ ((row j).trans (row i).symm)
    intro eqv
    exact g.outside (H.f 0) ((congrArg g.block center).trans ((congrArg g.block eqv.symm).trans (row j)))
  have hole : g.mate (H.f 0)∉T := by
    rw [center]
    exact fun hm=>(span h).mp (form ▸ List.mem_append_right _ hm) rfl
  exact stuck (sparse_neighbours_force_growth g simple H far tn tl long rfl off full hole absent
    b inj shield along pair hit1 thin1 thinLast)

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.sparse_shield_cycle_repairs
