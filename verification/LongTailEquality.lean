import LongTailGeometry

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.rim_three from ShieldPacking
open scoped BigOperators
variable {α ι : Type} {e : α → α → Bool}

private theorem girth_le_walk {B : Type} {G : SimpleGraph B} {i : B}
    (v : G.Walk i i) (cy : v.IsCycle) : G.girth≤v.length :=
  ENat.toNat_le_toNat ((SimpleGraph.le_egirth.mp (le_refl G.egirth)) _ _ cy) (ENat.coe_ne_top _)

/-- Every edge joining two vertices on a shortest cycle occurs on the cycle.
The two arcs of a putative chord would each have length at least girth minus one. -/
private theorem shortest_edges {B : Type} (G : SimpleGraph B) {i a b : B}
    (w : G.Walk i i) (cy : w.IsCycle) (short : w.length=G.girth)
    (aOn : a∈w.support) (bOn : b∈w.support.tail) (ab : G.Adj a b) :
    s(a,b)∈w.edges := by
  classical
  by_contra off
  let c := w.rotate aOn
  have cc : c.IsCycle := cy.rotate aOn
  have len : c.length=w.length := by
    simpa only [SimpleGraph.Walk.length_edges] using (w.rotate_edges aOn).perm.length_eq
  have ib : b∈c.support := List.mem_of_mem_tail ((w.support_rotate aOn).perm.mem_iff.mpr bOn)
  have ac : s(a,b)∉c.edges := fun h => off ((w.rotate_edges aOn).perm.mem_iff.mp h)
  let L := c.takeUntil b ib
  let R := c.dropUntil b ib
  have both : L.append R=c := c.take_spec ib
  have lp : L.IsPath := cc.isPath_takeUntil ib
  have rp : R.IsPath := (both ▸ cc).isPath_of_append_right (SimpleGraph.Walk.not_nil_of_ne ab.ne)
  have nl : s(b,a)∉L.edges := fun h => ac (Sym2.eq_swap ▸ c.edges_takeUntil_subset ib h)
  have nr : s(a,b)∉R.edges := fun h => ac (c.edges_dropUntil_subset ib h)
  have lb := girth_le_walk _ ((SimpleGraph.Walk.cons_isCycle_iff L ab.symm).mpr ⟨lp,nl⟩)
  have rb := girth_le_walk _ ((SimpleGraph.Walk.cons_isCycle_iff R ab).mpr ⟨rp,nr⟩)
  simp only [SimpleGraph.Walk.length_cons] at lb rb
  have total := congrArg SimpleGraph.Walk.length both
  rw [SimpleGraph.Walk.length_append] at total
  have three := cy.three_le_length
  omega

/-- With fewer than four vertices per girth unit, nongrowth would make
the entire support consist of exactly one shortest quotient cycle. -/
private theorem equality_support [DecidableEq α] [DecidableEq ι] [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {f y : α} {T : List α} (hy : T.head?=some y) (nd : T.Nodup) (legal : EdgeChain e T)
    (long : 2≤T.length) (safe : ¬Uses T f (g.mate f)) (no : ¬UsableGrowth g f T)
    (small : T.length<4*g.quotientGraph.girth) :
    ∃i,∃w : g.quotientGraph.Walk i i,w.IsCycle ∧ w.length=g.quotientGraph.girth ∧
      g.quotientGraph.girth≤(T.toFinset.image g.block).card ∧ (∀u∈T, g.block u∈w.support.tail) ∧
      (∀b,∃j : Fin 5,g.coord.symm (b,j)∉T) := by
  classical
  letI := Fintype.ofFinite ι
  let X := T.toFinset
  let O := X.image g.block
  let Y := (shieldBlocks g f T).toFinset
  let fiber (b : ι) := X.filter (fun u=>g.block u=b)
  let score (b : ι) := (fiber b).card+(if b=g.block y then 1 else 0)
  let need (b : ι) := if b∈Y then 4 else 0
  have rootMem : y∈T := List.mem_of_mem_head? (Option.mem_def.mpr hy)
  have rootO : g.block y∈O := Finset.mem_image_of_mem g.block (List.mem_toFinset.mpr rootMem)
  have sub : Y⊆O := by
    intro b hb
    obtain ⟨q,z,r,last,bl⟩ := Set.mem_toFinset.mp hb
    exact Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr ((reach_perm r.ordinary.reach).mem_iff.mp
      (List.mem_of_getLast? last)),bl⟩
  have positive (b) (hb : b∈O) : 0<(fiber b).card := by
    obtain ⟨u,ut,bu⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨ut,bu⟩⟩
  have slots {b : ι} {n : ℕ} (F : Fin n ↪ α) (fill : ∀i,F i∈T ∧ g.block (F i)=b) :
      n≤(fiber b).card := by
    let send (i : Fin n) : fiber b := ⟨F i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (fill i).1,(fill i).2⟩⟩
    have inj : Function.Injective send := fun _ _ eqv=> F.injective (congrArg Subtype.val eqv)
    simpa using Fintype.card_le_of_injective send inj
  have atLeast (b) : need b≤score b := by
    by_cases inY : b∈Y
    case neg => simp [need,inY]
    have att := Set.mem_toFinset.mp inY
    by_cases root : b=g.block y
    · subst b
      obtain ⟨F,hF⟩ := CubicTrap.PentagonFactor.rim_three g no att
      have cnt := slots F hF
      simp [score,need,inY]
      omega
    · obtain ⟨F,hF⟩ := usable_four_in_trapped_block g hy nd legal no att root
      simpa [score,need,inY,root] using slots F hF
  have tot : ∑ b∈O, score b=X.card+1 := by
    have within : ∀u∈X,g.block u∈O := fun _ hu=>Finset.mem_image_of_mem _ hu
    have total := (Finset.card_eq_sum_card_fiberwise (f:=g.block) (s:=X) (t:=O) within).symm
    simp only [score,Finset.sum_add_distrib]
    rw [show (∑ b∈O, (fiber b).card)=X.card from total]
    simp [rootO]
  have req : ∑b∈O, need b=4*Y.card := by
    simp [need,Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub,Nat.mul_comm]
  obtain ⟨i,v,cv⟩ := (usable_or_quotient_cycle g simple f nd legal long safe).resolve_left no
  let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) (shieldBlocks g f T)
  let w := v.map emb.toHom
  have cw : w.IsCycle := cv.map emb.injective
  have lower := girth_le_walk w cw
  have vlen : w.length=v.length := SimpleGraph.Walk.length_map _ _
  have vcard : v.support.tail.toFinset.card=v.length := by
    rw [List.toFinset_card_of_nodup cv.support_nodup,List.length_tail,SimpleGraph.Walk.length_support]
    omega
  have size : v.length≤Y.card := by
    rw [←vcard]
    simpa [Y] using Finset.card_le_univ v.support.tail.toFinset
  have upper : X.card≤T.length := T.toFinset_card_le
  have order : (∑b∈O,need b)≤∑b∈O,score b := Finset.sum_le_sum (fun b _=>atLeast b)
  have tight : (∑b∈O,need b)=∑b∈O,score b := by omega
  have each := (Finset.sum_eq_sum_iff_of_le (s:=O) (fun b _=>atLeast b)).mp tight
  have all : O⊆Y := by
    intro b hb
    by_contra missing
    have pos := positive b hb
    have eqv : 0=score b := by simpa only [need,if_neg missing] using each b hb
    change 0=(fiber b).card+_ at eqv
    omega
  have bound : ∀b,(fiber b).card≤4 := by
    intro b
    by_cases bo : b∈O
    · have eqv := each b bo
      simp only [need,if_pos (all bo),score] at eqv
      omega
    · have empty : fiber b=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
        intro u h
        obtain ⟨mem,eqv⟩ := Finset.mem_filter.mp h
        exact bo (Finset.mem_image.mpr ⟨u,mem,eqv⟩))
      simp [empty]
  have allWalk : v.support.tail.toFinset=Finset.univ := by
    apply Finset.eq_univ_of_card
    change v.support.tail.toFinset.card=_
    rw [vcard]
    have cardT : Fintype.card (shieldBlocks g f T)=Y.card := by simp [Y]
    omega
  have bo := Finset.card_le_card sub
  refine ⟨_,w,cw,by omega,show g.quotientGraph.girth≤O.card by omega,?_,?_⟩
  · intro u hu
    have bb : g.block u∈shieldBlocks g f T :=
      Set.mem_toFinset.mp (all (Finset.mem_image_of_mem g.block (List.mem_toFinset.mpr hu)))
    have vOn : (⟨g.block u,bb⟩ : shieldBlocks g f T)∈v.support.tail := by
      apply List.mem_toFinset.mp
      rw [allWalk]
      exact Finset.mem_univ _
    have mapped:=List.mem_map_of_mem (f:=emb.toHom) vOn
    simpa only [w,SimpleGraph.Walk.support_map,List.map_tail] using mapped
  · intro b
    by_cases allPort : ∀ j : Fin 5, g.coord.symm (b,j)∈T
    case neg => push_neg at allPort; exact allPort
    exfalso
    let F : Fin 5 ↪ α := ⟨fun j=>g.coord.symm (b,j),fun _ _ eqv=>congrArg Prod.snd (g.coord.symm.injective eqv)⟩
    have support (j) : F j∈T ∧ g.block (F j)=b := ⟨allPort j,by simp [F,Frame.block]⟩
    have low := slots F support
    have high := bound b
    omega

/-- A protected rooted segment that cannot reach any allowed exterior
neighbour contains at least four vertices per unit of quotient girth. -/
theorem protected_segment_before_four_girth [Finite ι]
    (g : Frame α ι e) (simple : g.simplePorts) {f y : α} {T : List α}
    (hy : T.head?=some y) (nd : T.Nodup) (legal : EdgeChain e T)
    (long : 2≤T.length) (safe : ¬Uses T f (g.mate f)) (small : T.length<4*g.quotientGraph.girth) :
    UsableGrowth g f T := by
  classical
  by_contra no
  obtain ⟨i,w,cy,short,size,covered,punctured⟩ := equality_support g simple hy nd legal long safe no small
  let X := T.toFinset
  have sub : allowedCrossings g f X⊆w.edges.toFinset := by
    intro edge mem
    obtain ⟨u,inside,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨um,vm,_⟩ := Finset.mem_filter.mp inside
    have a := List.mem_of_mem_tail (covered _ (List.mem_toFinset.mp um))
    have b := covered _ (List.mem_toFinset.mp vm)
    exact List.mem_toFinset.mpr (shortest_edges g.quotientGraph w cy short a b ⟨u,rfl,rfl⟩)
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup cy.edges_nodup,SimpleGraph.Walk.length_edges,short] at count
  have holes (b) (_ : b∈X.image g.block) : ∃j : Fin 5,g.coord.symm (b,j)∉X := by
    obtain ⟨j,miss⟩ := punctured b
    exact ⟨j,fun h=>miss (List.mem_toFinset.mp h)⟩
  have enough := count.trans (size.trans (gaps_of_punctured g X holes))
  obtain ⟨E,sm,cover⟩ := gap_segment_budget g simple f X enough
  have ne : T≠[] := by rintro rfl; simp at long
  obtain ⟨Q,z,x,step,last,out,ed,ok⟩ := sparse_segment_exit g nd legal (List.getLast?_eq_getLast ne) safe E
    (fun u hu v hv uv clear => cover u (List.mem_toFinset.mpr hu) v (List.mem_toFinset.mpr hv) uv clear)
    (sm.trans T.toFinset_card_le)
  exact no ⟨Q,z,x,step.elim (fun eqv => eqv ▸ .refl) (fun pair => .single pair),last,out,ed,ok⟩

/-- For every seam type the strict suffix forces a return or the hole at
length at most four times the quotient girth minus one. -/
theorem rotated_return_through_four_girth_boundary [DecidableEq α] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (short : T.length<4*g.quotientGraph.girth) :
    ∃ Q z, ShieldRoot g f T Q ∧ Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      Q.getLast?=some z ∧ (withoutEdge e f (g.mate f) z h=true ∨
        ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  have st : ¬Uses T f (g.mate f) := fun used => safe (by
    simpa [List.append_assoc] using CubicTrap.PentagonFactor.prefix_uses (A++[c]) used)
  exact rotated_return_of_usable g front back distinct root long nd leg span first
    (protected_segment_before_four_girth g simple root (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
      (List.chain'_cons'.mp (List.chain'_append.mp leg).2.1).2 long st short)

end CubicTrap.PentagonFactor.CrossedContacts

#print axioms CubicTrap.PentagonFactor.CrossedContacts.rotated_return_through_four_girth_boundary
