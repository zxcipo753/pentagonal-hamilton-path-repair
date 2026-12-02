import LongTailGeometry

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.CrossedContacts.rim_neighbours from FirstContactObstruction
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentEscape.listing from PentEscapeFrame

variable {α ι : Type} {e : α → α → Bool}

private def footprint [DecidableEq ι] (g : Frame α ι e) : Sym2 α → Finset ι :=
  Sym2.lift ⟨fun u v => {g.block u,g.block v},fun _ _ => Finset.pair_comm _ _⟩

private theorem covers_first [DecidableEq ι] (g : Frame α ι e) (x y : α) :
    g.block x ∈ footprint g s(x,y) := by
  change g.block x ∈ ({g.block x,g.block y} : Finset ι)
  simp

private theorem footprint_size [DecidableEq ι] (g : Frame α ι e) (a : Sym2 α) :
    (footprint g a).card ≤ 2 := by
  induction a using Sym2.inductionOn with | _ x y =>
    change ({g.block x,g.block y} : Finset ι).card ≤ 2
    exact Finset.card_le_two

/-- Allowed internal edges unused by the reference order. -/
def spareEdges [DecidableEq α] (g : Frame α ι e) (f : α) (P : List α) : Finset (Sym2 α) :=
  ((P.toFinset.product P.toFinset).filter
    (fun uv : α × α => e uv.1 uv.2 = true ∧ s(uv.1,uv.2) ≠ s(f,g.mate f) ∧ s(uv.1,uv.2) ∉ edges P)).image
    (fun uv : α × α => s(uv.1,uv.2))

private theorem spare_mem [DecidableEq α] (g : Frame α ι e) {P : List α} {f z v : α}
    (hm : z ∈ P) (vm : v ∈ P) (ed : e z v = true) (unmarked : s(z,v) ≠ s(f,g.mate f))
    (unused : ¬Uses P z v) : s(z,v) ∈ spareEdges g f P := by
  unfold spareEdges
  apply Finset.mem_image.mpr
  exact ⟨(z,v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr hm,List.mem_toFinset.mpr vm⟩, ed,unmarked,unused⟩,rfl⟩

/-- The original path edges and all spare edges are disjoint members of
every cover of the allowed graph induced by the segment. -/
theorem spares_within_budget [DecidableEq α] (g : Frame α ι e) {P : List α} {f : α}
    (nd : P.Nodup) (legal : EdgeChain e P) (safe : ¬Uses P f (g.mate f)) (E : Finset (Sym2 α))
    (covers : ∀ u ∈ P, ∀ v ∈ P, e u v = true → s(u,v) ≠ s(f,g.mate f) → s(u,v) ∈ E) :
    (spareEdges g f P).card + (P.length - 1) ≤ E.card := by
  let X := (edges P).toFinset
  have inside (z) (hz : z ∈ spareEdges g f P) : z ∈ E ∧ z ∉ X := by
    unfold spareEdges at hz
    obtain ⟨⟨u,v⟩,pair,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨both,ed,free,off⟩ := Finset.mem_filter.mp pair
    have mem := Finset.mem_product.mp both
    exact ⟨covers u (List.mem_toFinset.mp mem.1) v (List.mem_toFinset.mp mem.2) ed free,
      fun inX => off (Multiset.mem_toFinset.mp inX)⟩
  have parts : Disjoint (spareEdges g f P) X := Finset.disjoint_left.mpr (fun {_} h => (inside _ h).2)
  have sub : spareEdges g f P ∪ X ⊆ E := by
    intro a entry
    rcases Finset.mem_union.mp entry with spare|orig
    · exact (inside _ spare).1
    · induction a using Sym2.inductionOn with | _ u v =>
        have used : Uses P u v := Multiset.mem_toFinset.mp orig
        exact covers _ (uses_mem used) _ (uses_mem_right used) (uses_legal g.symm legal used)
          (fun eqv => safe (show s(f,g.mate f) ∈ edges P from eqv ▸ used))
  have cap := Finset.card_le_card sub
  have size : X.card = P.length - 1 := (Multiset.toFinset_card_of_nodup (edges_nodup nd)).trans (edges_card P)
  rwa [Finset.card_union_of_disjoint parts,size] at cap

/-- If the moving end is trapped, its attainable quotient blocks are covered
by at most as many unordered edges as there are unused allowed internal edges.
The cover includes the shield and discards a redundant spare rim edge. -/
theorem surplus_block_bound [Finite ι] [DecidableEq α] (g : Frame α ι e) {P : List α} {f z : α}
    (nd : P.Nodup) (endp : P.getLast? = some z) (no : ¬UsableGrowth g f P) :
    Nat.card (shieldBlocks g f P) ≤ 2 * (spareEdges g f P).card := by
  classical
  let J := spareEdges g f P
  let shield := s(f,g.mate f)
  let H := insert shield J
  have incident {Q : List α} {w v : α} (run : ShieldRoot g f P Q) (tip : Q.getLast? = some w)
      (edge : e w v = true) (off : ¬Uses P w v) : s(w,v) ∈ H := by
    by_cases eqv : s(w,v) = shield
    · exact Finset.mem_insert.mpr (.inl eqv)
    have inside : v ∈ P := Classical.byContradiction (fun outside => no ⟨Q,w,v,run,tip,outside,edge,eqv⟩)
    exact Finset.mem_insert.mpr (.inr (spare_mem g
      ((reach_perm run.ordinary.reach).mem_iff.mp (List.mem_of_getLast? tip)) inside edge eqv off))
  let B := frameRim g z
  have zero : B.f 0 = z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have chooseRim : ∃ i : Fin 5, (i = 1 ∨ i = 4) ∧ ¬Uses P z (B.f i) := by
    by_cases used : Uses P z (B.f 1)
    · exact ⟨4,.inr rfl,fun hit => CubicTrap.PentagonFactor.impossible_end nd
        (fun eqv => (by decide : (1 : Fin 5) ≠ 4) (B.f.injective eqv)) used hit (.inr endp)⟩
    · exact ⟨1,.inl rfl,used⟩
  obtain ⟨i,near,unused⟩ := chooseRim
  let j := s(z,B.f i)
  have same : g.block z = g.block (B.f i) := by simp [B,frameRim,CubicTrap.PentEscape.listing,Frame.block]
  have rim : e z (B.f i) = true := by
    rw [←zero]
    rcases near with rfl|rfl
    · exact (B.adj ..).mpr (.inr (.inl rfl))
    · exact (B.adj ..).mpr (.inl rfl)
  have hJ : j ∈ J := (Finset.mem_insert.mp (incident .refl endp rim unused)).resolve_left
    (same_block_unmarked (f:=f) g same)
  have alt : ∃ d ∈ H, d ≠ j ∧ g.block z ∈ footprint g d := by
    obtain ⟨N,inj,adj⟩ := CubicTrap.PentagonFactor.CrossedContacts.rim_neighbours g z
    have many (r t : Fin 3) (diff : r ≠ t) : Uses P z (N r) → ¬Uses P z (N t) :=
      fun a b => CubicTrap.PentagonFactor.impossible_end nd (fun h => diff (inj h)) a b (.inr endp)
    obtain ⟨r,t,rt,ur,ut⟩ : ∃ r t : Fin 3, r ≠ t ∧ ¬Uses P z (N r) ∧ ¬Uses P z (N t) := by
      by_cases a : Uses P z (N 0)
      · exact ⟨1,2,by decide,many 0 1 (by decide) a,many 0 2 (by decide) a⟩
      by_cases b : Uses P z (N 1)
      · exact ⟨0,2,by decide,a,many 1 2 (by decide) b⟩
      exact ⟨0,1,by decide,a,b⟩
    have diff : s(z,N r) ≠ s(z,N t) := fun eqv => rt (inj
      ((Sym2.eq_iff.mp eqv).elim And.right (fun pair => pair.2.trans pair.1)))
    by_cases first : s(z,N r) = j
    · exact ⟨_,incident .refl endp (adj t) ut,fun h => diff (first.trans h.symm),covers_first g _ _⟩
    · exact ⟨_,incident .refl endp (adj r) ur,first,covers_first g _ _⟩
  obtain ⟨d,hd,dj,zd⟩ := alt
  let S := H.erase j
  let V := S.biUnion (footprint g)
  have covered (b : shieldBlocks g f P) : b.val ∈ V := by
    obtain ⟨Q,w,run,tip,bloc⟩ := b.property
    obtain ⟨N,inj,adj⟩ := CubicTrap.PentagonFactor.CrossedContacts.rim_neighbours g w
    obtain ⟨t,off⟩ : ∃ t : Fin 3, ¬Uses P w (N t) := by
      by_contra! use
      have either := neighbors_of_two nd (show N 0 ≠ N 1 from fun k => (by decide : (0 : Fin 3) ≠ 1) (inj k))
        (use 0) (use 1) (use 2)
      rcases either with h|h
      all_goals have bad := inj h; contradiction
    have inH := incident run tip (adj t) off
    by_cases eqv : s(w,N t) = j
    · have block : g.block w = g.block z := by
        change s(w,N t) = s(z,B.f i) at eqv
        rcases Sym2.eq_iff.mp eqv with p|p
        · exact congrArg g.block p.1
        · exact (congrArg g.block p.1).trans same.symm
      exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_erase.mpr ⟨dj,hd⟩,(bloc.symm.trans block) ▸ zd⟩
    · exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_erase.mpr ⟨eqv,inH⟩,bloc ▸ covers_first g _ _⟩
  let put (b : shieldBlocks g f P) : V := ⟨b.val,covered b⟩
  have inj : Function.Injective put := fun b c hv => Subtype.ext (congrArg (fun i : V => i.val) hv)
  letI := Fintype.ofFinite (shieldBlocks g f P)
  have card := Fintype.card_le_of_injective put inj
  rw [Fintype.card_coe,←Nat.card_eq_fintype_card] at card
  have cap := Finset.card_biUnion_le_card_mul S (footprint g) 2 (fun a _ => footprint_size g a)
  have erase := Finset.card_erase_add_one (Finset.mem_insert_of_mem hJ : j ∈ H)
  have insert := Finset.card_insert_le shield J
  change S.card + 1 = H.card at erase
  change H.card ≤ J.card + 1 at insert
  change V.card ≤ S.card * 2 at cap
  change Nat.card (shieldBlocks g f P) ≤ 2 * J.card
  omega

/-- At arbitrary length, fewer than half the quotient girth in spare edges
forces a protected exterior contact of the rooted segment. -/
theorem surplus_forces_growth [Finite ι] [DecidableEq α] (g : Frame α ι e) (simple : g.simplePorts)
    {P : List α} {f : α} (nd : P.Nodup) (legal : EdgeChain e P) (long : 2 ≤ P.length)
    (safe : ¬Uses P f (g.mate f)) (few : 2 * (spareEdges g f P).card < g.quotientGraph.girth) :
    UsableGrowth g f P := by
  classical
  by_contra no
  have ne : P ≠ [] := by rintro rfl; simp at long
  have count := surplus_block_bound g nd (List.getLast?_eq_getLast ne) no
  obtain ⟨i,v,cy⟩ := (usable_or_quotient_cycle g simple f nd legal long safe).resolve_left no
  let S := shieldBlocks g f P
  letI := Fintype.ofFinite S
  let emb : g.quotientGraph.induce S ↪g g.quotientGraph := SimpleGraph.Embedding.induce S
  have lower := (SimpleGraph.le_egirth.mp (le_refl g.quotientGraph.egirth)) _
    (v.map emb.toHom) (cy.map emb.injective)
  rw [SimpleGraph.Walk.length_map] at lower
  have bound : g.quotientGraph.girth ≤ v.length := ENat.toNat_le_toNat lower (ENat.coe_ne_top _)
  have upper := cy.support_nodup.length_le_card
  simp only [List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel] at upper
  change Nat.card S ≤ _ at count
  rw [Nat.card_eq_fintype_card] at count
  change v.length ≤ Fintype.card S at upper
  omega

theorem surplus_suffix_return [DecidableEq α] [Finite ι]
    (g : Frame α ι e) (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (budget : 2 * (spareEdges g f T).card < g.quotientGraph.girth) :
    ∃ Q z, ShieldRoot g f T Q ∧ Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      Q.getLast?=some z ∧ (withoutEdge e f (g.mate f) z h=true ∨
        ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  have st : ¬Uses T f (g.mate f) := fun used => safe (by
    simpa [List.append_assoc] using CubicTrap.PentagonFactor.prefix_uses (A++[c]) used)
  apply rotated_return_of_usable g front back distinct root long nd leg span first
  exact surplus_forces_growth g simple (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
    (List.chain'_cons'.mp (List.chain'_append.mp leg).2.1).2 long st budget

/-- Count all allowed internal edges by rim gaps and occupied matching pairs. -/
theorem budget_with_surplus [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (simple : g.simplePorts) (f : α) (X : Finset α) :
    ∃ E : Finset (Sym2 α), E.card+(rimGaps g X).card≤X.card+(allowedCrossings g f X).card ∧
      ∀u∈X,∀v∈X,e u v=true → s(u,v)≠s(f,g.mate f) → s(u,v)∈E := by
  classical
  let next (u : α) := g.coord.symm (g.block u,(g.coord u).2+1)
  let R := X.filter (fun u => next u∈X)
  let M := (X.filter (fun u => g.mate u∈X ∧ s(u,g.mate u)≠s(f,g.mate f))).image (fun u => s(u,g.mate u))
  have project : Set.InjOn (Sym2.map g.block) M := by
    intro a ha b hb eqv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    change s(g.block u,g.block (g.mate u))=s(g.block v,g.block (g.mate v)) at eqv
    rcases Sym2.eq_iff.mp eqv with ⟨l,r⟩|⟨l,r⟩
    · rw [simple u v l r]
    · have rev := simple u (g.mate v) l (r.trans (congrArg g.block (g.invol v).symm))
      rw [rev,g.invol v,Sym2.eq_swap]
  have mcard : M.card=(allowedCrossings g f X).card := by
    rw [← Finset.card_image_of_injOn project]
    simp [M,allowedCrossings,Finset.image_image,Function.comp_def,Sym2.map_pair_eq]
  have rplus := Finset.card_sdiff_add_card_eq_card (show R⊆X from Finset.filter_subset _ _)
  let rim := R.image (fun u => s(u,next u))
  refine ⟨rim ∪ M,?_,?_⟩
  · have cap := Finset.card_union_le rim M
    have rimCap : rim.card≤R.card := Finset.card_image_le
    change (rim ∪ M).card+(X\R).card≤_
    omega
  intro u hu v hv arc unmarked
  rcases (g.adj u v).mp arc with rfl|⟨block,lv|rv⟩
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hv,unmarked⟩,rfl⟩)
  · have vn : next u=v := g.coord.injective (by simp only [next,Equiv.apply_symm_apply]; exact Prod.ext block lv.symm)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨u,Finset.mem_filter.mpr ⟨hu,vn ▸ hv⟩,congrArg (fun a => s(u,a)) vn⟩)
  · have un : next v=u := g.coord.injective (by simp only [next,Equiv.apply_symm_apply]; exact Prod.ext block.symm rv.symm)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨hv,un ▸ hu⟩,(congrArg (fun a => s(v,a)) un).trans Sym2.eq_swap⟩)

/-- Occupied quotient blocks in which the suffix contains all five ports. -/
def fullBlocks [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (X : Finset α) : Finset ι :=
  (X.image g.block).filter (fun b => ∀j : Fin 5, g.coord.symm (b,j) ∈ X)

/-- Every occupied pentagon either is full or contributes a distinct clockwise gap. -/
theorem gap_full_count [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (X : Finset α) :
    (X.image g.block).card ≤ (rimGaps g X).card + (fullBlocks g X).card := by
  classical
  let gapImage := (rimGaps g X).image g.block
  have inc : X.image g.block ⊆ gapImage ∪ fullBlocks g X := by
    intro b hb
    by_cases full : ∀j : Fin 5, g.coord.symm (b,j) ∈ X
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,full⟩)
    push_neg at full
    obtain ⟨j,absent⟩ := full
    obtain ⟨u,hu,ub⟩ := Finset.mem_image.mp hb
    let F := Finset.univ.filter (fun i : Fin 5 => g.coord.symm (b,i) ∈ X)
    have re : g.coord.symm (b,(g.coord u).2) = u := by rw [← ub]; exact g.coord.symm_apply_apply u
    have non : (g.coord u).2 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [re]⟩
    have miss : j ∉ F := fun inside => absent (Finset.mem_filter.mp inside).2
    have cyclic : ∀ F : Finset (Fin 5), F.Nonempty → (∃ i, i ∉ F) → ∃ i ∈ F, i+1 ∉ F := by decide
    obtain ⟨i,hi,hn⟩ := cyclic F ⟨_,non⟩ ⟨_,miss⟩
    let v := g.coord.symm (b,i)
    have vb : g.block v = b := by simp [v,Frame.block]
    have nv : g.coord.symm (g.block v,(g.coord v).2+1) = g.coord.symm (b,i+1) := by simp [v,Frame.block]
    apply Finset.mem_union_left _
    apply Finset.mem_image.mpr
    refine ⟨v,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).2,?_⟩,vb⟩
    exact fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nv ▸ (Finset.mem_filter.mp h).2⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))

/-- Subtracting the original path edges expresses the spare-edge budget in
terms of the number of allowed crossings and clockwise rim gaps. -/
theorem spare_gap_budget [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (simple : g.simplePorts) {f : α} {P : List α} (nd : P.Nodup) (legal : EdgeChain e P)
    (long : 2 ≤ P.length) (safe : ¬Uses P f (g.mate f)) :
    (spareEdges g f P).card + (rimGaps g P.toFinset).card ≤ (allowedCrossings g f P.toFinset).card + 1 := by
  obtain ⟨E,count,cover⟩ := budget_with_surplus g simple f P.toFinset
  have size := spares_within_budget g nd legal safe E (fun u hu v hv => cover u
    (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr hv))
  have n := P.toFinset_card_le
  omega

/-- A terminal segment with at most one independent occupied quotient
cycle has a protected exterior contact whenever twice its number of
full pentagons plus two is less than the quotient girth. -/
theorem unicyclic_full_block_growth [Finite ι] [DecidableEq α] [DecidableEq ι]
    (g : Frame α ι e) (simple : g.simplePorts) {f : α} {P : List α}
    (nd : P.Nodup) (legal : EdgeChain e P) (long : 2 ≤ P.length) (safe : ¬Uses P f (g.mate f))
    (edges : (allowedCrossings g f P.toFinset).card ≤ (P.toFinset.image g.block).card)
    (few : 2*((fullBlocks g P.toFinset).card+1) < g.quotientGraph.girth) : UsableGrowth g f P := by
  apply surplus_forces_growth g simple nd legal long safe
  have upper := spare_gap_budget g simple nd legal long safe
  have holes := gap_full_count g P.toFinset
  omega

theorem gap_surplus_growth [Finite ι] [DecidableEq α] [DecidableEq ι] (g : Frame α ι e)
    (simple : g.simplePorts) {f : α} {P : List α} (nd : P.Nodup) (legal : EdgeChain e P)
    (long : 2 ≤ P.length) (safe : ¬Uses P f (g.mate f))
    (few : 2*((allowedCrossings g f P.toFinset).card+1-(rimGaps g P.toFinset).card) <
      g.quotientGraph.girth) : UsableGrowth g f P := by
  apply surplus_forces_growth g simple nd legal long safe
  have upper := spare_gap_budget g simple nd legal long safe
  omega

end CubicTrap.PentagonFactor.CrossedContacts
#print axioms CubicTrap.PentagonFactor.CrossedContacts.surplus_block_bound
#print axioms CubicTrap.PentagonFactor.CrossedContacts.surplus_suffix_return
#print axioms CubicTrap.PentagonFactor.CrossedContacts.unicyclic_full_block_growth
#print axioms CubicTrap.PentagonFactor.CrossedContacts.gap_surplus_growth
