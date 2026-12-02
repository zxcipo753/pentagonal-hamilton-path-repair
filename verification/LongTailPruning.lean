import FirstContactTransfer
import ShieldPacking
namespace CubicTrap.PentagonFactor.LongTailPruning
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.FirstContact.frozen from FirstContactTransfer
open private CubicTrap.PentagonFactor.safe_step from ProtectedArm
variable {α ι : Type} [DecidableEq α] {e : α → α → Bool}

private theorem guard_root (g : Frame α ι e) {f : α} {P Q : List α}
    (safe : ¬Uses P f (g.mate f)) (run : Rooted (withoutEdge e f (g.mate f)) P Q) :
    ShieldRoot g f P Q := by
  suffices ShieldRoot g f P Q ∧ ¬Uses Q f (g.mate f) from this.1
  induction run with
  | refl => exact ⟨.refl,safe⟩
  | tail _ step ih =>
    have fresh := CubicTrap.PentagonFactor.safe_step step ih.2
    exact ⟨ih.1.tail ⟨right_change_relation step (fun _ _ _ _ ed => withoutEdge_le _ _ _ ed),fresh⟩,fresh⟩

/-- Attaching a disjoint prefix to a sealed suffix preserves exactly its attainable
tip blocks. Every protected rooted order of the longer path fixes that prefix. -/
theorem sealed_prefix (g : Frame α ι e) {f : α} (K S : List α) (ne : S≠[])
    (disj : ∀v∈K, v∉S) (ss : ¬Uses S f (g.mate f)) (ks : ¬Uses (K++S) f (g.mate f))
    (closed : ¬UsableGrowth g f S) :
    ¬UsableGrowth g f (K++S) ∧ shieldBlocks g f (K++S)=shieldBlocks g f S ∧
    ∀ {V}, ShieldRoot g f (K++S) V → ∃Y, ShieldRoot g f S Y ∧ V=K++Y := by
  let k := withoutEdge e f (g.mate f)
  have quiet : AvoidsPrefix k S K := by
    intro T z rt last v mem
    cases ed : k z v with
    | false => rfl
    | true =>
      change withoutEdge e f (g.mate f) z v=true at ed
      simp only [withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at ed
      exact (closed ⟨T,z,v,guard_root g ss rt,last,disj v mem,ed.1,
        fun eqv => ed.2 (Sym2.eq_swap.trans eqv)⟩).elim
  have project {V} (run : ShieldRoot g f (K++S) V) : ∃Y, ShieldRoot g f S Y ∧ V=K++Y := by
    obtain ⟨Y,rr,form⟩ := CubicTrap.PentagonFactor.FirstContact.frozen k K S ne quiet run.deleted
    exact ⟨Y,guard_root g ss rr,form⟩
  have nonempty {Y} (run : ShieldRoot g f S Y) : Y≠[] := by
    intro eqv
    have len := (reach_perm run.ordinary.reach).length_eq
    exact ne (List.length_eq_zero_iff.mp (by simpa [eqv] using len.symm))
  refine ⟨?_,Set.ext (fun b => ⟨?_,?_⟩),fun r=>project r⟩
  · rintro ⟨V,z,x,run,last,out,edge,ok⟩
    obtain ⟨Y,rr,rfl⟩ := project run
    rw [List.getLast?_append_of_ne_nil _ (nonempty rr)] at last
    exact closed ⟨Y,z,x,rr,last,fun v=>out (List.mem_append_right _ v),edge,ok⟩
  · rintro ⟨V,z,run,last,hz⟩
    obtain ⟨Y,rr,rfl⟩ := project run
    exact ⟨Y,z,rr,(List.getLast?_append_of_ne_nil _ (nonempty rr)).symm.trans last,hz⟩
  · rintro ⟨Y,z,rr,last,hz⟩
    exact ⟨K++Y,z,guard_root g ks (rooted_prefix K rr.deleted),
      (List.getLast?_append_of_ne_nil _ (nonempty rr)).trans last,hz⟩

/-- A trapped suffix must retain a cycle in the intersection of the two
root-sensitive density regions. This tests the ports left on the tail even
when the original arm has a cycle and the rerooted arm has a different one. -/
theorem intersection_forces_arrival [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) (K S : List α) {r y : α} (D : Set ι) (hr : (K++S).head?=some r)
    (hy : S.head?=some y) (nd : (K++S).Nodup) (leg : EdgeChain e (K++S))
    (sl : EdgeChain e S) (length : 2≤S.length) (ss : ¬Uses S f (g.mate f))
    (ks : ¬Uses (K++S) f (g.mate f))
    (forest : (g.quotientGraph.induce (denseComplement g (K++S) r D ∩ denseComplement g S y D)).IsAcyclic) :
    ArmArrival g f S D := by
  classical
  by_contra bad
  have no : ¬UsableGrowth g f S := fun growth => bad (.inl growth)
  have avoid {b : ι} (h : b∈shieldBlocks g f S) : b∉D := fun hd=>bad (.inr ⟨b,h,hd⟩)
  have sep := List.nodup_append.mp nd
  have sn : S≠[] := by rintro rfl; simp at hy
  obtain ⟨closed,eqv,_⟩ := sealed_prefix g K S sn (fun _ v=>sep.2.2 v) ss ks no
  have incl : shieldBlocks g f S ⊆ denseComplement g (K++S) r D ∩ denseComplement g S y D := by
    intro b hit
    have longhit : b∈shieldBlocks g f (K++S) := eqv.symm ▸ hit
    exact ⟨⟨or_iff_not_imp_left.mpr (usable_four_in_trapped_block g hr nd leg closed longhit),avoid hit⟩,
      ⟨or_iff_not_imp_left.mpr (usable_four_in_trapped_block g hy sep.2.1 sl no hit),avoid hit⟩⟩
  obtain ⟨i,w,cyc⟩ := (usable_or_quotient_cycle g simple f sep.2.1 sl length ss).resolve_left no
  let emb := g.quotientGraph.induceHomOfLE incl
  exact forest (w.map emb.toHom) (cyc.map emb.injective)

open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation

/-- In a trapped suffix, every attainable tip in a three-port root block
sees the fixed root along its pentagon. -/
theorem thin_root_closes (g : Frame α ι e) {f y z : α} {S Q : List α}
    (hy : S.head?=some y) (nd : S.Nodup) (length : 2≤S.length)
    (closed : ¬UsableGrowth g f S) (thin : ¬FourIn g S (g.block y))
    (run : ShieldRoot g f S Q) (tip : Q.getLast?=some z) (same : g.block z=g.block y) :
    withoutEdge e f (g.mate f) z y=true := by
  classical
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have row (i : Fin 5) : g.block (B.f i)=g.block y :=
    (CubicTrap.PentagonFactor.rim_blocks g B i).trans ((congrArg g.block zero).trans same)
  have perm := reach_perm run.ordinary.reach
  have diff := CubicTrap.PentagonFactor.ends_separate (perm.nodup_iff.mpr nd)
    (perm.length_eq ▸ length) (run.ordinary.head.trans hy) tip
  have arc1 : e z (B.f 1)=true := zero ▸ (B.adj 0 _).mpr (.inr (.inl rfl))
  have arc4 : e z (B.f 4)=true := zero ▸ (B.adj 0 _).mpr (.inl rfl)
  have prot {v : α} (bv : g.block v=g.block y) : s(z,v)≠s(f,g.mate f) :=
    same_block_unmarked g (same.trans bv.symm)
  have inside (i : Fin 5) (adj : e z (B.f i)=true) : B.f i∈S := by
    by_contra no
    exact closed ⟨Q,z,B.f i,run,tip,no,adj,prot (row i)⟩
  suffices arc : e z y=true by
    simp only [withoutEdge,arc,Bool.true_and,decide_eq_true_eq]
    exact fun eqv=>prot rfl (Sym2.eq_swap.trans eqv)
  by_contra no
  have n1 : y≠B.f 1 := fun eqv=>no (eqv ▸ arc1)
  have n4 : y≠B.f 4 := fun eqv=>no (eqv ▸ arc4)
  let ports : Fin 3 → Fin 5 := ![0,1,4]
  have ip : Function.Injective ports := by decide
  let sel : Fin 4 → α := Fin.cases y (fun i => B.f (ports i))
  have off (i : Fin 3) : y≠B.f (ports i) := by
    fin_cases i
    · exact zero.symm ▸ diff
    · exact n1
    · exact n4
  have inj : Function.Injective sel := by
    intro a b eqv
    refine Fin.cases ?_ (fun i=>?_) a eqv
    · refine Fin.cases (fun _=>rfl) (fun j h=>(off j h).elim) b
    · refine Fin.cases (fun h=>(off i h.symm).elim) (fun j h=>congrArg Fin.succ (ip (B.f.injective h))) b
  apply thin
  refine ⟨⟨sel,inj⟩,fun i=>?_⟩
  refine Fin.cases ⟨List.mem_of_mem_head? (Option.mem_def.mpr hy),rfl⟩ (fun j=>⟨?_,row _⟩) i
  fin_cases j
  · exact zero.symm ▸ perm.mem_iff.mp (List.mem_of_getLast? tip)
  · exact inside 1 arc1
  · exact inside 4 arc4

/-- In an original arm with a feedback block, a suffix retaining at most
three ports of that block has an exterior contact or a target arrival,
unless a protected suffix order closes along the rim of its root block. -/
theorem cut_cycle_or_close [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) (K S : List α) {r y : α} (D : Set ι) (b : ι) (hr : (K++S).head?=some r)
    (hy : S.head?=some y) (nd : (K++S).Nodup) (leg : EdgeChain e (K++S))
    (sl : EdgeChain e S) (length : 2≤S.length) (ss : ¬Uses S f (g.mate f))
    (ks : ¬Uses (K++S) f (g.mate f)) (thin : ¬FourIn g S b)
    (forest : (g.quotientGraph.induce {j | j∈denseComplement g (K++S) r D ∧ j≠b}).IsAcyclic) :
    ArmArrival g f S D ∨ (b=g.block y ∧ ∃Q z, ShieldRoot g f S Q ∧ Q.getLast?=some z ∧
      g.block z=b ∧ withoutEdge e f (g.mate f) z y=true) := by
  classical
  by_cases arr : ArmArrival g f S D
  · exact .inl arr
  right
  have no : ¬UsableGrowth g f S := fun growth => arr (.inl growth)
  have sep := List.nodup_append.mp nd
  have sn : S≠[] := by rintro rfl; simp at hy
  obtain ⟨closed,eqv,_⟩ := sealed_prefix g K S sn (fun _ v=>sep.2.2 v) ss ks no
  have hit : b∈shieldBlocks g f S := by
    by_contra bad
    obtain ⟨i,w,cyc⟩ := (usable_or_quotient_cycle g simple f sep.2.1 sl length ss).resolve_left no
    have incl : shieldBlocks g f S ⊆ {j | j∈denseComplement g (K++S) r D ∧ j≠b} := by
      intro j hj
      exact ⟨⟨or_iff_not_imp_left.mpr (usable_four_in_trapped_block g hr nd leg closed (eqv.symm ▸ hj)),
        fun hd=>arr (.inr ⟨j,hj,hd⟩)⟩,fun eq=>bad (eq ▸ hj)⟩
    let emb := g.quotientGraph.induceHomOfLE incl
    exact forest (w.map emb.toHom) (cyc.map emb.injective)
  have br : b=g.block y := Classical.byContradiction (fun diff =>
    thin (usable_four_in_trapped_block g hy sep.2.1 sl no hit diff))
  obtain ⟨Q,z,run,t,loc⟩ := hit
  exact ⟨br,Q,z,run,t,loc,thin_root_closes g hy sep.2.1 length no (br ▸ thin) run t (loc.trans br)⟩

/-- At the first excluded length of the four-port bound, a nongrowing
suffix can be closed along the rim of its root by protected rotations. -/
private theorem thin_block_of_girth [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) {f y : α}
    {S : List α} (hy : S.head?=some y) (nd : S.Nodup) (leg : EdgeChain e S)
    (length : 2≤S.length) (safe : ¬Uses S f (g.mate f))
    (bound : S.length < 4*g.quotientGraph.girth) :
    UsableGrowth g f S ∨ (g.block y∈shieldBlocks g f S ∧ ¬FourIn g S (g.block y)) := by
  classical
  by_cases growth : UsableGrowth g f S
  · exact .inl growth
  right
  let T := shieldBlocks g f S
  letI := Fintype.ofFinite T
  obtain ⟨i,v,cy⟩ := (usable_or_quotient_cycle g simple f nd leg length safe).resolve_left growth
  let emb : g.quotientGraph.induce T ↪g g.quotientGraph := SimpleGraph.Embedding.induce T
  have lower := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _
    (v.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have girth := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  change g.quotientGraph.girth≤v.length at girth
  have size := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at size
  change v.length≤Fintype.card T at size
  have thin : ∃b : T, ¬FourIn g S b.val := by
    by_contra! full
    choose F hF using full
    let send (x : T × Fin 4) : S.toFinset := ⟨F x.1 x.2,List.mem_toFinset.mpr (hF x.1 x.2).1⟩
    have inj : Function.Injective send := by
      rintro ⟨b,j⟩ ⟨d,k⟩ eqv
      have eqp : F b j=F d k := congrArg Subtype.val eqv
      have eqb : b=d := Subtype.ext (((hF b j).2.symm.trans (congrArg g.block eqp)).trans (hF d k).2)
      obtain rfl := eqb
      exact congrArg (fun t=>(b,t)) ((F b).injective eqp)
    have count := Fintype.card_le_of_injective send inj
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at count
    have le := S.toFinset_card_le
    omega
  obtain ⟨b,thin⟩ := thin
  have eqb : b.val=g.block y := Classical.byContradiction
    (fun diff=>thin (usable_four_in_trapped_block g hy nd leg growth b.property diff))
  exact ⟨eqb ▸ b.property,eqb ▸ thin⟩

theorem girth_boundary_closes [Finite ι] (g : Frame α ι e) (simple : g.simplePorts) {f y : α}
    {S : List α} (hy : S.head?=some y) (nd : S.Nodup) (leg : EdgeChain e S)
    (length : 2≤S.length) (safe : ¬Uses S f (g.mate f))
    (bound : S.length < 4*g.quotientGraph.girth) :
    UsableGrowth g f S ∨ ∃Q z, ShieldRoot g f S Q ∧ Q.getLast?=some z ∧
      g.block z=g.block y ∧ withoutEdge e f (g.mate f) z y=true := by
  by_cases no : UsableGrowth g f S
  · exact .inl no
  obtain ⟨⟨Q,z,rr,tip,loc⟩,thin⟩ := (thin_block_of_girth g simple hy nd leg length safe bound).resolve_left no
  exact .inr ⟨Q,z,rr,tip,loc,thin_root_closes g hy nd length no thin rr tip loc⟩

/-- When the seam enters the suffix from a different pentagon, even its
fixed block needs four ports in a trapped suffix. Prepending the seam
changes the fixed block without adding a vertex to the block being counted. -/
theorem external_root_four (g : Frame α ι e) {S : List α} {f y c : α}
    (hy : S.head?=some y) (nd : (c::S).Nodup) (leg : EdgeChain e (c::S))
    (ss : ¬Uses S f (g.mate f)) (cs : ¬Uses (c::S) f (g.mate f))
    (apart : g.block y≠g.block c) (no : ¬UsableGrowth g f S)
    (hit : g.block y∈shieldBlocks g f S) : FourIn g S (g.block y) := by
  have sn : S≠[] := by rintro rfl; simp at hy
  have sep : ∀v∈[c],v∉S := by
    intro v hv
    simpa only [List.mem_singleton.mp hv] using (List.nodup_cons.mp nd).1
  obtain ⟨closed,eqv,_⟩ := sealed_prefix g [c] S sn sep ss cs no
  have hh : g.block y∈shieldBlocks g f (c::S) := eqv.symm ▸ hit
  obtain ⟨F,hF⟩ := usable_four_in_trapped_block g (show (c::S).head?=some c from rfl) nd leg closed hh apart
  refine ⟨F,fun i=>⟨?_,(hF i).2⟩⟩
  exact (List.mem_cons.mp (hF i).1).resolve_left (fun eqc=>apart ((hF i).2.symm.trans (congrArg g.block eqc)))

theorem matching_seam_boundary [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {S : List α} {f y c : α} (hy : S.head?=some y) (nd : (c::S).Nodup)
    (leg : EdgeChain e (c::S)) (length : 2≤S.length) (ss : ¬Uses S f (g.mate f))
    (cs : ¬Uses (c::S) f (g.mate f)) (apart : g.block y≠g.block c)
    (bound : S.length < 4*g.quotientGraph.girth) : UsableGrowth g f S := by
  by_contra no
  obtain ⟨hit,thin⟩ := (thin_block_of_girth g simple hy (List.nodup_cons.mp nd).2
    (List.chain'_cons'.mp leg).2 length ss bound).resolve_left no
  exact thin (external_root_four g hy nd leg ss cs apart no hit)

/-- Cutting the old residual cycle forces an arrival at arbitrary depth
when the seam immediately preceding the new root is a matching edge. -/
theorem matching_seam_cycle_cut [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) (K S : List α) {r y c : α} (D : Set ι) (b : ι)
    (hr : (K++c::S).head?=some r) (hy : S.head?=some y)
    (nd : (K++c::S).Nodup) (leg : EdgeChain e (K++c::S))
    (length : 2≤S.length) (ss : ¬Uses S f (g.mate f)) (cs : ¬Uses (c::S) f (g.mate f))
    (ks : ¬Uses (K++c::S) f (g.mate f)) (apart : g.block y≠g.block c)
    (thin : ¬FourIn g S b)
    (forest : (g.quotientGraph.induce {j | j∈denseComplement g (K++c::S) r D ∧ j≠b}).IsAcyclic) :
    ArmArrival g f S D := by
  have cut := (List.chain'_append.mp leg).2.1
  have sl := (List.chain'_cons'.mp cut).2
  have form : (K++[c])++S=K++c::S := by simp
  have alt := cut_cycle_or_close g simple f (K++[c]) S D b (form ▸ hr) hy (form ▸ nd)
    (form ▸ leg) sl length ss (form ▸ ks) thin (form ▸ forest)
  by_contra bad
  obtain ⟨eqb,Q,z,run,tip,loc,_⟩ := alt.resolve_left bad
  have hit : g.block y∈shieldBlocks g f S := ⟨Q,z,run,tip,loc.trans eqb⟩
  exact thin (eqb.symm ▸ external_root_four g hy (List.nodup_append.mp nd).2.1 cut ss cs apart
    (fun grow=>bad (.inl grow)) hit)

end CubicTrap.PentagonFactor.LongTailPruning
#print axioms CubicTrap.PentagonFactor.LongTailPruning.sealed_prefix
#print axioms CubicTrap.PentagonFactor.LongTailPruning.intersection_forces_arrival
#print axioms CubicTrap.PentagonFactor.LongTailPruning.cut_cycle_or_close
#print axioms CubicTrap.PentagonFactor.LongTailPruning.girth_boundary_closes
#print axioms CubicTrap.PentagonFactor.LongTailPruning.matching_seam_boundary
#print axioms CubicTrap.PentagonFactor.LongTailPruning.matching_seam_cycle_cut
