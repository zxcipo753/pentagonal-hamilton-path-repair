import MateHolePorts
import RankTwoTerminal
import SquareRouteDisagreement

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentEscape.Next from PentEscape
open private matching adjacent accessible successor valid directions local_data clockwise counter from RankTwoTerminal
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.rim_surject from PuncturedDensity
open private CubicTrap.PentagonFactor.ShieldRoot.safe from ShieldDepartures
open private CubicTrap.PentagonFactor.mark_mem from SquareRouteDisagreement
open private CubicTrap.Alternating.pair_mem from LadderLocal
variable {α ι : Type} {e : α → α → Bool}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private theorem three_rim_table : ∀(s : Fin 5 → Fin 3) (t : Fin 5), valid s t →
    (Finset.univ.filter fun i=>matching s t i ∨ accessible s t i).card≤3 →
    ∃x, (∀i,matching s t i ↔ i=x) ∧ (∀i,accessible s t i ↔ adjacent i x) := by
  decide

/-- A complete terminal candidate, disjoint from the root and shield blocks,
with at most three matching partners in the rooted path support. -/
def SparseTerminal (g : Frame α ι e) (f : α) (A : List α) (r : α) (b : ι) : Prop :=
  ∃B : Rim e g.mate, g.block (B.f 0)=b ∧ b≠g.block r ∧ b≠g.block f ∧
    b≠g.block (g.mate f) ∧ (∀i,B.f i∈A) ∧
    ∃S : Finset (Fin 5), S.card≤3 ∧ ∀i,g.mate (B.f i)∈A → i∈S

private theorem live_tip {g : Frame α ι e} {f : α} {A Q : List α} {z : α}
    (stuck : ¬UsableGrowth g f A) (arr : ShieldRoot g f A Q) (tip : Q.getLast?=some z)
    (off : g.block z≠g.block f) (far : g.block z≠g.block (g.mate f)) : g.mate z∈A := by
  by_contra absent
  apply stuck ⟨Q,z,g.mate z,arr,tip,absent,(g.adj ..).mpr (.inl rfl),?_⟩
  intro hit
  rcases Sym2.eq_iff.mp hit with u|u
  · exact off (congrArg g.block u.1)
  · exact far (congrArg g.block u.1)

private theorem rim_reach_quiet (g : Frame α ι e) (B : Rim e g.mate)
    {A Q : List α} {f : α} {t j : Fin 5} (nq : Q.Nodup) (law : EdgeChain e Q)
    (safe : ¬Uses A f (g.mate f)) (arr : ShieldRoot g f A Q) (last : Q.getLast?=some (B.f t))
    (ha : accessible (directions Q B) t j) :
    ∃V,ShieldRoot g f A V ∧ Quiet g Q V ∧ V.getLast?=some (B.f j) := by
  rcases ha with rfl|⟨k,hk,nxt⟩
  · exact ⟨Q,arr,.refl,last⟩
  have chord : e (B.f t) (B.f k)=true := (B.adj t _).mpr
    (hk.elim (fun eqv=>.inl (congrArg B.f eqv)) (fun eqv=>.inr (.inl (congrArg B.f eqv))))
  have dir : CubicTrap.PentEscape.Next Q (B.f k) (B.f j) := by
    rcases nxt with ⟨rfl,c⟩|⟨rfl,c⟩
    · exact (clockwise Q B k).mp c
    · simpa using (counter Q nq B (k-1)).mp c
  obtain ⟨L,R,form⟩ := dir
  let V := L++B.f k::(B.f j::R).reverse
  have pv : Pivot e Q (B.f t) (B.f k) (B.f j) V := ⟨last,chord,L,R,form,rfl⟩
  have same := (CubicTrap.PentagonFactor.rim_blocks g B t).trans
    (CubicTrap.PentagonFactor.rim_blocks g B k).symm
  have count := matchCount_neutral g.mate g.invol pv.balance (B.external k t) (B.external k j)
  have quiet : Quiet g Q V := .single ⟨pv.move,(neutral_right g law pv.move count.symm).1⟩
  exact ⟨V,arr.tail ⟨pv.move,pv.keeps_absent (CubicTrap.PentagonFactor.ShieldRoot.safe arr safe)
    (fun eqv=>same_block_unmarked (f:=f) g same (Sym2.eq_swap.trans eqv.symm))⟩,quiet,pv.last⟩

/-- A trapped terminal pentagon with three available matching partners uses
only the middle matching port of a consecutive triple. Both neighbouring
ports can be exposed in the same rooted orbit. -/
theorem sparse_terminal_signature (g : Frame α ι e) (B : Rim e g.mate)
    {A Q : List α} {f r : α} {t : Fin 5} (nd : A.Nodup) (leg : EdgeChain e A)
    (safe : ¬Uses A f (g.mate f)) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (off : g.block (B.f 0)≠g.block r)
    (near : g.block (B.f 0)≠g.block f) (far : g.block (B.f 0)≠g.block (g.mate f))
    (full : ∀j,B.f j∈A) (S : Finset (Fin 5)) (small : S.card≤3)
    (res : ∀j,g.mate (B.f j)∈A → j∈S) (arr : ShieldRoot g f A Q)
    (last : Q.getLast?=some (B.f t)) :
    ∃x : Fin 5, (∀j,Uses Q (B.f j) (g.mate (B.f j)) ↔ j=x) ∧
      (∀j,j=x-1 ∨ j=x+1 → ∃V,ShieldRoot g f A V ∧ V.getLast?=some (B.f j)) ∧
      ∀j,g.mate (B.f j)∈A ↔ j=x ∨ j=x-1 ∨ j=x+1 := by
  classical
  let s := directions Q B
  have pm := reach_perm arr.ordinary.reach
  have nq := pm.nodup_iff.mpr nd
  have data := local_data g B nq (reach_path g.symm leg arr.ordinary.reach)
    (arr.ordinary.head.trans root) (Ne.symm off) (fun j=>pm.mem_iff.mpr (full j)) last
  have val : valid s t := ⟨(data t).1 rfl,fun i=>⟨(data i).2.1,(data i).2.2.1⟩,fun i=>(data i).2.2.2.1⟩
  have use (i) : matching s t i ↔ Uses Q (B.f i) (g.mate (B.f i)) := (data i).2.2.2.2
  have reach (j) (ha : accessible s t j) : ∃V,ShieldRoot g f A V ∧ V.getLast?=some (B.f j) := by
    obtain ⟨V,run,_,tip⟩ := rim_reach_quiet g B nq (reach_path g.symm leg arr.ordinary.reach) safe arr last ha
    exact ⟨V,run,tip⟩
  have inside {j} (hj : matching s t j ∨ accessible s t j) : g.mate (B.f j)∈A := by
    rcases hj with hj|hj
    · exact pm.mem_iff.mp (uses_mem_right ((use j).mp hj))
    obtain ⟨V,run,tv⟩ := reach j hj
    exact live_tip stuck run tv (fun eqv=>near ((CubicTrap.PentagonFactor.rim_blocks g B j).symm.trans eqv))
      (fun eqv=>far ((CubicTrap.PentagonFactor.rim_blocks g B j).symm.trans eqv))
  have sub : (Finset.univ.filter fun i=>matching s t i ∨ accessible s t i) ⊆ S :=
    fun i hi=>res i (inside (Finset.mem_filter.mp hi).2)
  obtain ⟨x,unique,side⟩ := three_rim_table s t val ((Finset.card_le_card sub).trans small)
  have yes (i) (hi : i=x ∨ i=x-1 ∨ i=x+1) : g.mate (B.f i)∈A :=
    inside (hi.elim (fun h=>.inl ((unique i).mpr h)) (fun h=>.inr ((side i).mpr h)))
  let triple : Finset (Fin 5) := {x,x-1,x+1}
  have ct : triple.card=3 := (show ∀x : Fin 5, ({x,x-1,x+1} : Finset (Fin 5)).card=3 by decide) x
  have mem (i) : i∈triple ↔ i=x ∨ i=x-1 ∨ i=x+1 := by simp [triple]
  have eqv : triple=S := Finset.eq_of_subset_of_card_le (fun i hi=>res _ (yes _ ((mem i).mp hi))) (ct ▸ small)
  exact ⟨x,fun i=>(use i).symm.trans (unique i),fun i hi=>reach i ((side i).mpr hi),
    fun i=>⟨fun h=>(mem i).mp (eqv.symm ▸ res i h),yes i⟩⟩

open private CubicTrap.PentagonFactor.prefix_uses from ArmFive

private theorem entry_used (g : Frame α ι e) (B : Rim e g.mate) {r : α} {L : List α}
    (leg : EdgeChain e (r::L)) (off : g.block r≠g.block (B.f 0)) (inside : B.f 0∈r::L) :
    ∃j,Uses (r::L) (B.f j) (g.mate (B.f j)) := by
  induction L generalizing r with
  | nil =>
    have eqv : B.f 0=r := by simpa using inside
    exact (off (congrArg g.block eqv.symm)).elim
  | cons y L ih =>
    by_cases same : g.block y=g.block (B.f 0)
    · obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B same
      have step := g.symm _ _ (List.chain'_cons.mp leg).1
      have m := ((g.adj ..).mp step).resolve_right (fun h=>off (h.1.symm.trans same))
      refine ⟨j,?_⟩
      rw [←m]
      exact uses_symm (CubicTrap.Alternating.pair_mem [] r (B.f j) L)
    · have rm : B.f 0≠r := fun eqv=>off (congrArg g.block eqv.symm)
      obtain ⟨j,use⟩ := ih (List.chain'_cons.mp leg).2 same ((List.mem_cons.mp inside).resolve_left rm)
      exact ⟨j,CubicTrap.PentagonFactor.prefix_uses [r] use⟩

/-- Every actual crossing leaving a sparse terminal block inserts its crossed
matching edge. Deleting its unique attachment would disconnect the block from
the root of the resulting path. -/
theorem sparse_cross_gain (g : Frame α ι e) {f r u : α} {A Q U : List α} (nd : A.Nodup)
    (leg : EdgeChain e A) (safe : ¬Uses A f (g.mate f)) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (run : ShieldRoot g f A Q) (cross : Cross g Q U u)
    (sparse : SparseTerminal g f A r (g.block u)) : AddsPort g Q U u := by
  classical
  obtain ⟨B,loc,off,near,far,full,S,small,res⟩ := sparse
  obtain ⟨j,hj⟩ := CubicTrap.PentagonFactor.rim_surject g B loc.symm
  have l₀ := (cross_blocks cross).1
  obtain ⟨v,last,lv⟩ : ∃v,Q.getLast?=some v ∧ g.block v=g.block (B.f 0) := by
    cases h : Q.getLast? with
    | none => simp [h] at l₀
    | some v => exact ⟨v,rfl,(by simpa [h] using l₀ : g.block v=g.block u).trans loc.symm⟩
  obtain ⟨t,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B lv
  obtain ⟨x,unique,_,_⟩ := sparse_terminal_signature g B nd leg safe stuck root
    (loc.symm ▸ off) (loc.symm ▸ near) (loc.symm ▸ far) full S small res run last
  rcases cross.kind with gain|⟨_,_,_,loss,fresh⟩
  · exact gain
  exfalso
  rw [g.invol,show s(g.mate u,u)=s(u,g.mate u) from Sym2.eq_swap] at loss fresh
  have rt : Rooted e A U := run.ordinary.tail cross.move
  have member : B.f 0∈U := (reach_perm rt.reach).mem_iff.mpr (full 0)
  obtain ⟨L,form⟩ := List.head?_eq_some_iff.mp (rt.head.trans root)
  obtain ⟨i,ui⟩ := entry_used g B (form ▸ reach_path g.symm leg rt.reach)
    (fun eqv=>off (loc.symm.trans eqv.symm)) (form ▸ member)
  have uu : s(B.f i,g.mate (B.f i))∈matchingEdges g.mate U :=
    (CubicTrap.PentagonFactor.mark_mem g _ _).mpr (form.symm ▸ ui)
  have qj : Uses Q (B.f j) (g.mate (B.f j)) := by
    apply (CubicTrap.PentagonFactor.mark_mem g _ _).mp
    rw [loss,hj]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
  have qi : Uses Q (B.f i) (g.mate (B.f i)) := (CubicTrap.PentagonFactor.mark_mem g _ _).mp
    (loss ▸ Multiset.mem_add.mpr (.inl uu))
  have eqv : i=j := ((unique i).mp qi).trans ((unique j).mp qj).symm
  rw [eqv,hj] at uu
  exact fresh uu

/-- Two sparse terminal pentagons cannot be consecutive in the actual
crossing trace, even when arbitrary quiet rotations precede each crossing. -/
theorem sparse_cross_separated (g : Frame α ι e) {f r u : α} {A Q U : List α} (nd : A.Nodup)
    (leg : EdgeChain e A) (safe : ¬Uses A f (g.mate f)) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (run : ShieldRoot g f A Q) (runU : ShieldRoot g f A U)
    (cross : Cross g Q U u) :
    ¬(SparseTerminal g f A r (g.block u) ∧ SparseTerminal g f A r (g.block (g.mate u))) := by
  rintro ⟨s,t⟩
  obtain ⟨_,_,_,gain,_⟩ := sparse_cross_gain g nd leg safe stuck root run cross s
  obtain ⟨_,_,_,loss,_⟩ := sparse_cross_gain g nd leg safe stuck root runU
    (cross.flip (reach_path g.symm leg run.ordinary.reach)) t
  have h₁ := congrArg Multiset.card gain
  have h₂ := congrArg Multiset.card loss
  simp only [Multiset.card_add,Multiset.card_singleton] at h₁ h₂
  omega

open private CubicTrap.PentagonFactor.pivot_adds from MateHolePorts
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation

/-- Both side ports of the resident triple give actual matching crossings.
Their destination blocks are attained and cannot be sparse terminal blocks.
The statement is independent of the number of cycles in the quotient. -/
theorem sparse_side_neighbours (g : Frame α ι e) (B : Rim e g.mate)
    {A : List α} {f r : α} (nd : A.Nodup) (leg : EdgeChain e A)
    (safe : ¬Uses A f (g.mate f)) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (off : g.block (B.f 0)≠g.block r)
    (near : g.block (B.f 0)≠g.block f) (far : g.block (B.f 0)≠g.block (g.mate f))
    (full : ∀j,B.f j∈A) (S : Finset (Fin 5)) (small : S.card≤3)
    (res : ∀j,g.mate (B.f j)∈A → j∈S) (attained : g.block (B.f 0)∈shieldBlocks g f A) :
    ∃x : Fin 5, (∀j,g.mate (B.f j)∈A ↔ j=x ∨ j=x-1 ∨ j=x+1) ∧
      ∀j,j=x-1 ∨ j=x+1 → g.block (g.mate (B.f j))∈shieldBlocks g f A ∧
        ¬SparseTerminal g f A r (g.block (g.mate (B.f j))) := by
  classical
  obtain ⟨Q,z,run,tip,bz⟩ := attained
  obtain ⟨t,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B bz
  obtain ⟨x,_,right,dests⟩ := sparse_terminal_signature g B nd leg safe stuck root off near far
    full S small res run tip
  refine ⟨x,dests,?_⟩
  intro j step
  obtain ⟨V,arr,last⟩ := right j step
  have pm := reach_perm arr.ordinary.reach
  have nV := pm.nodup_iff.mpr nd
  have lV := reach_path g.symm leg arr.ordinary.reach
  have live := (dests j).mpr (.inr step)
  obtain ⟨u,U,pv⟩ := pivot_at last (pm.mem_iff.mpr live)
    (fun h=>g.outside _ (congrArg g.block h)) ((g.adj ..).mpr (.inl rfl))
  obtain ⟨c,use,_,setC⟩ := sparse_terminal_signature g B nd leg safe stuck root off near far
    full S small res arr last
  have same : c=x := (show ∀a b:Fin 5,(∀i,(i=a ∨ i=a-1 ∨ i=a+1) ↔ i=b ∨ i=b-1 ∨ i=b+1) → a=b by decide)
    c x (fun i=>(setC i).symm.trans (dests i))
  have ne : j≠c := by
    rw [same]
    rcases step with rfl|rfl
    · exact (by decide : ∀i:Fin 5, i-1≠i) x
    · exact (by decide : ∀i:Fin 5, i+1≠i) x
  have nontriv : B.f j≠u := by
    intro eqv
    have used := CubicTrap.SwitchGeometry.pivot_used pv
    rw [←eqv] at used
    exact ne ((use j).mp (uses_symm used))
  have plus := CubicTrap.PentagonFactor.pivot_adds g nV lV pv nontriv
  have cr : Cross g V U (B.f j) := ⟨pv.move,.inl plus⟩
  have atU : ShieldRoot g f A U := by
    refine arr.tail ⟨pv.move,pv.keeps_absent (CubicTrap.PentagonFactor.ShieldRoot.safe arr safe) ?_⟩
    intro eqv
    rcases Sym2.eq_iff.mp eqv with h|h
    · exact far ((CubicTrap.PentagonFactor.rim_blocks g B j).symm.trans (congrArg g.block h.2.symm))
    · exact near ((CubicTrap.PentagonFactor.rim_blocks g B j).symm.trans (congrArg g.block h.1.symm))
  have loc := CubicTrap.PentagonFactor.rim_blocks g B j
  refine ⟨⟨U,u,atU,pv.last,?_⟩,fun bad=>sparse_cross_separated g nd leg safe stuck root arr atU cr ⟨?_,bad⟩⟩
  · simpa [pv.last] using (cross_blocks cr).2
  · exact ⟨B,loc.symm,loc ▸ off,loc ▸ near,loc ▸ far,full,S,small,res⟩

/-- At a sparse terminal block, any two distinct actual crossing ports are
nonadjacent on its pentagon, even if the departures use different orders. -/
theorem sparse_two_cross_far (g : Frame α ι e) {f r u v : α} {A Q U V W : List α}
    (nd : A.Nodup) (leg : EdgeChain e A) (safe : ¬Uses A f (g.mate f)) (stuck : ¬UsableGrowth g f A)
    (root : A.head?=some r) (run₁ : ShieldRoot g f A Q) (run₂ : ShieldRoot g f A V)
    (cross₁ : Cross g Q U u) (cross₂ : Cross g V W v) (same : g.block u=g.block v) (uv : u≠v)
    (sp : SparseTerminal g f A r (g.block u)) :
    (g.coord v).2≠(g.coord u).2+1 ∧ (g.coord u).2≠(g.coord v).2+1 := by
  obtain ⟨_,first,_,_,nu⟩ := sparse_cross_gain g nd leg safe stuck root run₁ cross₁ sp
  obtain ⟨_,second,_,_,nv⟩ := sparse_cross_gain g nd leg safe stuck root run₂ cross₂ (same ▸ sp)
  obtain ⟨B,loc,off,near,far,full,S,small,res⟩ := sp
  obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B loc.symm
  obtain ⟨j,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B (same.symm.trans loc.symm)
  have o := loc.symm ▸ off
  have n := loc.symm ▸ near
  have f' := loc.symm ▸ far
  obtain ⟨x,ux,_,rx⟩ := sparse_terminal_signature g B nd leg safe stuck root o n f'
    full S small res run₁ first.1
  obtain ⟨y,uy,_,ry⟩ := sparse_terminal_signature g B nd leg safe stuck root o n f'
    full S small res run₂ second.1
  have yx : y=x := (show ∀a b:Fin 5,(∀k,(k=a ∨ k=a-1 ∨ k=a+1) ↔ k=b ∨ k=b-1 ∨ k=b+1) → a=b by decide)
    y x (fun k=>(ry k).symm.trans (rx k))
  subst y
  have si := ((rx i).mp (live_tip stuck run₁ first.1 near far)).resolve_left
    (fun eqv=>nu ((CubicTrap.PentagonFactor.mark_mem g _ _).mpr ((ux i).mpr eqv)))
  have sj := ((rx j).mp (live_tip stuck run₂ second.1 (same ▸ near) (same ▸ far))).resolve_left
    (fun eqv=>nv ((CubicTrap.PentagonFactor.mark_mem g _ _).mpr ((uy j).mpr eqv)))
  have dist := (show ∀x i j : Fin 5,(i=x-1 ∨ i=x+1) → (j=x-1 ∨ j=x+1) → j≠i-1 ∧ j≠i+1 by decide)
    x i j si sj
  have blocked : e (B.f i) (B.f j)≠true := by
    intro edge
    rcases (B.adj ..).mp edge with h|h|h
    · exact dist.1 (B.f.injective h)
    · exact dist.2 (B.f.injective h)
    · exact B.external i j h.symm
  exact ⟨fun e₁=>blocked ((g.adj ..).mpr (.inr ⟨same,.inl e₁⟩)),
    fun e₂=>blocked ((g.adj ..).mpr (.inr ⟨same,.inr e₂⟩))⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.sparse_terminal_signature
#print axioms CubicTrap.PentagonFactor.ShieldPort.sparse_cross_separated
#print axioms CubicTrap.PentagonFactor.ShieldPort.sparse_side_neighbours
#print axioms CubicTrap.PentagonFactor.ShieldPort.sparse_two_cross_far
