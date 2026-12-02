import PhysicalCycleBalance

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private swept swept_reached from CycleSignBalance
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private bit_used from SparseShieldCycle
variable {α ι : Type} {e : α → α → Bool}

/-- The two arcs from block one have complementary end masks. When every
ordinary crossing has a missing side and the two shield-side signatures
are comparable, each of the two masks is constant on the entire hexagon. -/
private theorem arc_table : ∀ x : Mask 3,
    (∀j : Fin 6,j≠0 → swept x j j=false ∨ swept x j (j-1)=false) →
    (let u:=flip x 0; let v:=flip (swept x 5) 5
     ((u 0=true → v 0=true) ∧ (u 5=true → v 5=true)) ∨
     ((v 0=true → u 0=true) ∧ (v 5=true → u 5=true))) →
    (let u:=flip x 0; let v:=flip (swept x 5) 5
     ((∀j,u j=false) ∧ (∀j,v j=true)) ∨ ((∀j,v j=false) ∧ (∀j,u j=true))) := by
  decide +kernel

/-- All six cycle edges can be absent at one arrival of the rooted path
and present at another. The two orders are genuine rotations of one seed. -/
theorem two_constant_hexagon_masks (At : Fin 6 → Mask 3 → Prop)
    (step : ∀j x,At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (start : ∃x,At 1 x)
    (miss : ∀j x,At j x → j≠0 → x j=false ∨ x (j-1)=false)
    (comparable : ∀u v, At 0 u → At 0 v →
      ((u 0=true → v 0=true) ∧ (u 5=true → v 5=true)) ∨
      ((v 0=true → u 0=true) ∧ (v 5=true → u 5=true))) :
    At 0 (fun _=>false) ∧ At 0 (fun _=>true) := by
  obtain ⟨x,hx⟩ := start
  have arrival := swept_reached At (fun j m hm away=>(step j m hm away).1) x hx
  have left := (step 1 x hx (by decide)).2
  have right := (step 5 (swept x 5) (arrival 5 (by decide)) (by decide)).1
  have uniform := arc_table x (fun j away=>miss j _ (arrival j away) away) (comparable _ _ left right)
  rcases uniform with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact ⟨(funext lo) ▸ left,(funext hi) ▸ right⟩
  · exact ⟨(funext lo) ▸ right,(funext hi) ▸ left⟩

/-- A shield port used by the high arrival but absent at the low arrival
must be one of the two side ports of the pentagon. -/
private theorem changed_shield_port (g : Frame α ι e) (H : Rim e g.mate)
    {A Q V : List α} {a : α} {i : Fin 5} {z x : α} (far : i=2 ∨ i=3)
    (nd : A.Nodup) (law : EdgeChain e A) (root : A.head?=some a) (off : g.block (H.f 0)≠g.block a)
    (full : ∀j,H.f j∈A) (hole : g.mate (H.f 0)∉A) (outer : g.mate (H.f i)∉A)
    (stuck : ¬UsableGrowth g (H.f i) A) (rq : ShieldRoot g (H.f i) A Q) (rv : ShieldRoot g (H.f i) A V)
    (tq : Q.getLast?=some z) (bq : g.block z=g.block (H.f 0))
    (bx : g.block x=g.block (H.f 0)) (low : ¬Uses Q x (g.mate x)) (high : Uses V x (g.mate x)) :
    x=H.f 1 ∨ x=H.f 4 := by
  obtain ⟨t,tz⟩ := CubicTrap.PentagonFactor.rim_surject g H bq
  obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g H bx
  have mid := (shield_arrival_signature g H far nd law root off full hole outer stuck rq (tz.symm ▸ tq)).1
  have resident := (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem_right high)
  have labels : j=0 ∨ j=i ∨ j=(-i) ∨ j=1 ∨ j=4 := by
    rcases far with rfl|rfl <;> fin_cases j <;> decide
  rcases labels with rfl|rfl|rfl|rfl|rfl
  · exact (hole resident).elim
  · exact (outer resident).elim
  · exact (low mid).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two constant masks occur in the physical path rotation component
if at every ordinary block at least one matching partner is missing. -/
theorem nonsaturated_hexagon_extremes [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    ∀ b : Fin 6 → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    ∀port : Fin 6 → α, (∀j,g.block (port j)=b j) → (∀j,g.block (g.mate (port j))=b (j+1)) →
    b 0∈S → b 1∈S → (∀j,j≠0 → ∃v,g.block v=b j ∧ g.mate v∉T) →
    MaskAt g (H.f i) T b port 0 (fun _=>false) ∧
    MaskAt g (H.f i) T b port 0 (fun _=>true) ∧
    ((port 0=H.f 1 ∧ g.mate (port 5)=H.f 4) ∨ (port 0=H.f 4 ∧ g.mate (port 5)=H.f 1)) ∧
    g.block h∉S := by
  classical
  intro P T S nd law span safe bad b inj shield pair port src dst hit0 hit1 missing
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
  have noHole : h∉T := center ▸ hole
  let At := MaskAt g (H.f i) T b port
  obtain ⟨Q,z,run,tip,loc⟩ := hit1
  have hx : At 1 (sideMask g port Q) := ⟨Q,⟨run,z,tip,loc⟩,rfl⟩
  have turns := physical_toggle_steps g simple tn tl long absent stuck (show T.head?=some (D.f 4) from rfl)
    b inj shield.symm (fun j _ {_} mem=>pair j _ mem) port src dst
  have atF := shield.trans (row i)
  have lastPort : g.block (g.mate (port 5))=b 0 := dst 5
  obtain ⟨lo,hi⟩ := two_constant_hexagon_masks At
    (fun j u reached away=>⟨(turns j u reached away).1,(turns j u reached away).2.1⟩) ⟨_,hx⟩ (by
      intro j u reached away
      obtain ⟨W,⟨rw',t,tipW,blockW⟩,_⟩ := reached
      have touched : b j∈S := ⟨W,t,rw',tipW,blockW⟩
      obtain ⟨notRoot,covered⟩ := whole _ touched
      have rootOff : g.block (D.f 4)≠b j := fun he=>notRoot (he.symm.trans (CubicTrap.PentagonFactor.rim_blocks g D 4))
      exact nonsaturation_misses_side g simple tn tl (show T.head?=some (D.f 4) from rfl)
        absent stuck b port src dst (fun he=>away (inj (he.trans shield.symm))) rootOff noHole
        (fun v bv nh=>List.mem_cons_of_mem _ (covered v bv nh)) (pair j) (by exact ‹sideMask g port W = u› ▸ ⟨W,⟨rw',t,tipW,blockW⟩,rfl⟩) (missing j away))
    (comparable_side_masks g H far tn tl (show T.head?=some (D.f 4) from rfl) off full hole absent stuck b port atF (src 0) lastPort)
  refine ⟨lo,hi,?_⟩
  obtain ⟨U,⟨ru,zU,tu,bu⟩,mu⟩ := lo
  obtain ⟨V,⟨rv,_,_,_⟩,mv⟩ := hi
  have used (j : Fin 6) := (bit_used g port mv j).mp rfl
  have unused (j : Fin 6) : ¬Uses U (port j) (g.mate (port j)) := fun h=>by
    have ne := (bit_used g port mu j).mpr h
    exact Bool.false_ne_true ne
  have side (x : α) (bx : g.block x=g.block (H.f 0)) (u : ¬Uses U x (g.mate x)) (v : Uses V x (g.mate x)) :=
    changed_shield_port g H far tn tl (show T.head?=some (D.f 4) from rfl) off full hole absent stuck
      ru rv tu (bu.trans atF) bx u v
  have leftSide := side (port 0) ((src 0).trans atF) (unused 0) (used 0)
  have rightSide := side (g.mate (port 5)) (lastPort.trans atF)
    (by rw [g.invol]; exact fun h=>unused 5 (uses_symm h)) (by rw [g.invol]; exact uses_symm (used 5))
  have distinct : port 0 ≠ g.mate (port 5) := by
    intro same
    have neighbour : g.block (g.mate (port 0))=g.block (g.mate (g.mate (port 5))) := congrArg (fun v=>g.block (g.mate v)) same
    rw [g.invol,dst,src] at neighbour
    exact (by decide : (1 : Fin 6)≠5) (inj neighbour)
  refine ⟨?_,?_⟩
  · rcases leftSide with l|l <;> rcases rightSide with r|r
    · exact (distinct (l.trans r.symm)).elim
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨l,r⟩
    · exact (distinct (l.trans r.symm)).elim
  intro holeIn
  have adj : g.quotientGraph.Adj (b 0) (g.block h) := ⟨H.f 0,atF.symm,congrArg g.block center⟩
  rcases pair 0 _ holeIn adj with l|r
  · have a := simple (H.f 0) (g.mate (port 5)) (atF.symm.trans lastPort.symm) (by
      rw [center,g.invol,src]; exact l)
    have mem := (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem_right (uses_symm (used 5)))
    apply noHole
    rwa [←g.invol (port 5),←a,center] at mem
  · have a := simple (H.f 0) (port 0) (atF.symm.trans (src 0).symm) (by rw [center,dst]; exact r)
    have mem := (reach_perm rv.ordinary.reach).mem_iff.mp (uses_mem_right (used 0))
    apply noHole
    rwa [←a,center] at mem
end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.nonsaturated_hexagon_extremes
