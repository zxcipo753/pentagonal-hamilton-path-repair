import LongTailEquality
import LongTailSurplus

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.prefix_uses from ArmFive
open private CubicTrap.PentagonFactor.rim_three from ShieldPacking
open scoped BigOperators
variable {α ι : Type} {e : α → α → Bool}

open private girth_le_walk from LongTailEquality

/-- Every edge joining two vertices on a cycle of length below twice the girth minus two occurs on the cycle.
The two arcs of a putative chord would each have length at least girth minus one. -/
private theorem short_cycle_edges {B : Type} (G : SimpleGraph B) {i a b : B}
    (w : G.Walk i i) (cy : w.IsCycle) (short : w.length+2<2*G.girth)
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

/-- Every occupied punctured pentagon contributes at least one rim gap. -/
private theorem gaps_on_region [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (X : Finset α) (B : Finset ι)
    (occupied : B⊆X.image g.block)
    (punctured : ∀b∈B,∃j : Fin 5,g.coord.symm (b,j)∉X) :
    B.card≤(rimGaps g X).card := by
  classical
  let next (u : α) := g.coord.symm (g.block u,(g.coord u).2+1)
  let R := X.filter (fun u => next u∈X)
  have coversGaps : B ⊆ (X\R).image g.block := by
    intro b bh
    obtain ⟨u,hu,bu⟩ := Finset.mem_image.mp (occupied bh)
    obtain ⟨absent,ha⟩ := punctured b bh
    let F := Finset.univ.filter (fun j : Fin 5 => g.coord.symm (b,j)∈X)
    have re : g.coord.symm (b,(g.coord u).2)=u := by
      rw [←bu]
      exact g.coord.symm_apply_apply u
    have inside : (g.coord u).2∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [re]⟩
    have missing : absent∉F := fun k => ha (Finset.mem_filter.mp k).2
    have table : ∀ F : Finset (Fin 5), F.Nonempty → (∃j,j∉F) → ∃j∈F,j+1∉F := by decide
    obtain ⟨j,hj,gap⟩ := table F ⟨_,inside⟩ ⟨_,missing⟩
    let v := g.coord.symm (b,j)
    have vb : g.block v=b := by simp [v,Frame.block]
    have vn : next v=g.coord.symm (b,j+1) := by simp [next,v,Frame.block]
    refine Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2,?_⟩,vb⟩
    exact fun inR => gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vn ▸ (Finset.mem_filter.mp inR).2⟩)
  exact (Finset.card_le_card coversGaps).trans Finset.card_image_le

/-- Ports outside a given set of attained blocks and complete pentagons
within the set each cost one vertex beyond the four-port estimate. -/
private theorem core_packing [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) {f y : α}
    {T : List α} (hy : T.head?=some y) (nd : T.Nodup) (leg : EdgeChain e T)
    (stuck : ¬UsableGrowth g f T) (K : Finset ι) (att : ∀b∈K,b∈shieldBlocks g f T) :
    let X := T.toFinset
    let F := K.filter (fun b=>∀j : Fin 5,g.coord.symm (b,j)∈X)
    let off := X.filter (fun u=>g.block u∉K)
    4*K.card+F.card+off.card≤T.length+1 := by
  classical
  let X := T.toFinset
  let F := K.filter (fun b=>∀j : Fin 5,g.coord.symm (b,j)∈X)
  let off := X.filter (fun u=>g.block u∉K)
  let fiber (b : ι) := X.filter (fun u=>g.block u=b)
  have slots {b : ι} {n : ℕ} (G : Fin n ↪ α) (fill : ∀i,G i∈T ∧ g.block (G i)=b) :
      n≤(fiber b).card := by
    let send (i : Fin n) : fiber b := ⟨G i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (fill i).1,(fill i).2⟩⟩
    have inj : Function.Injective send := fun _ _ eqv=> G.injective (congrArg Subtype.val eqv)
    simpa using Fintype.card_le_of_injective send inj
  have price (b) (bk : b∈K) : 4+(if b∈F then 1 else 0)≤(fiber b).card+(if b=g.block y then 1 else 0) := by
    by_cases full : b∈F
    · have every := (Finset.mem_filter.mp full).2
      let G : Fin 5 ↪ α := ⟨fun j=>g.coord.symm (b,j),fun _ _ eqv=>congrArg Prod.snd (g.coord.symm.injective eqv)⟩
      have support (j) : G j∈T ∧ g.block (G j)=b := ⟨List.mem_toFinset.mp (every j),by simp [G,Frame.block]⟩
      have low := slots G support
      simp only [if_pos full]
      omega
    by_cases root : b=g.block y
    · obtain ⟨G,fills⟩ := CubicTrap.PentagonFactor.rim_three g stuck (att b bk)
      have low := slots G fills
      simp only [if_neg full,if_pos root]
      omega
    · obtain ⟨G,fills⟩ := usable_four_in_trapped_block g hy nd leg stuck (att b bk) root
      simpa only [if_neg full,if_neg root,Nat.add_zero] using slots G fills
  have tot := Finset.sum_le_sum (s:=K) price
  have sumF : (∑b∈K,if b∈F then 1 else 0 : ℕ)=F.card := by
    simp [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (show F⊆K from Finset.filter_subset _ _)]
  have sumRoot : (∑b∈K,if b=g.block y then 1 else 0 : ℕ)≤1 := by
    by_cases m : g.block y∈K <;> simp [m]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,sumF] at tot
  have total := Finset.sum_card_fiberwise_eq_card_filter X K g.block
  change (∑b∈K,(fiber b).card)=_ at total
  let Z := X.filter (fun u=>g.block u∈K)
  have parts := Finset.card_sdiff_add_card_eq_card (show Z⊆X from Finset.filter_subset _ _)
  have offEq : X\Z=off := by ext u; simp [Z,off]; tauto
  rw [offEq] at parts
  change (∑b∈K,(fiber b).card)=Z.card at total
  have le := T.toFinset_card_le
  change X.card≤T.length at le
  change 4*K.card+F.card+off.card≤T.length+1
  omega

/-- Every matching edge not on the chordless cycle charges to a port
outside its blocks, regardless of which end originally presented the edge. -/
private theorem crossings_off_cycle [DecidableEq α] [DecidableEq ι] (g : Frame α ι e) (f : α) (X : Finset α)
    {i} (w : g.quotientGraph.Walk i i) (cy : w.IsCycle) (short : w.length+2<2*g.quotientGraph.girth) :
    (allowedCrossings g f X).card≤w.length+(X.filter (fun u=>g.block u∉w.support.tail.toFinset)).card := by
  classical
  let K := w.support.tail.toFinset
  let off := X.filter (fun u=>g.block u∉K)
  let ends := off.image (fun u=>s(g.block u,g.block (g.mate u)))
  have cover : allowedCrossings g f X⊆w.edges.toFinset∪ends := by
    intro edge mem
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨um,vm,_⟩ := Finset.mem_filter.mp hu
    by_cases a : g.block u∈K
    · by_cases b : g.block (g.mate u)∈K
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (short_cycle_edges g.quotientGraph w cy short
          (List.mem_of_mem_tail (List.mem_toFinset.mp a)) (List.mem_toFinset.mp b) ⟨u,rfl,rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g.mate u,Finset.mem_filter.mpr ⟨vm,b⟩,by rw [g.invol u,Sym2.eq_swap]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨um,a⟩,rfl⟩)
  have ub := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have endsBound : ends.card≤off.card := Finset.card_image_le
  rw [List.toFinset_card_of_nodup cy.edges_nodup,SimpleGraph.Walk.length_edges] at ub
  change (allowedCrossings g f X).card≤w.length+off.card
  omega

/-- In a protected trap there is a long attained quotient cycle, or the
physical edge surplus is paid for by ports beyond four per cycle block. -/
theorem cycle_surplus_budget [DecidableEq α] [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {f y : α} {T : List α} (hy : T.head?=some y) (nd : T.Nodup) (leg : EdgeChain e T)
    (long : 2≤T.length) (safe : ¬Uses T f (g.mate f)) (stuck : ¬UsableGrowth g f T) :
    8*g.quotientGraph.girth≤T.length+9 ∨
      ∃ E : Finset (Sym2 α), E.card+4*g.quotientGraph.girth≤2*T.length+1 ∧
        ∀u∈T,∀v∈T,e u v=true → s(u,v)≠s(f,g.mate f) → s(u,v)∈E := by
  classical
  obtain ⟨i,v,cv⟩ := (usable_or_quotient_cycle g simple f nd leg long safe).resolve_left stuck
  let emb := SimpleGraph.Embedding.induce (G:=g.quotientGraph) (shieldBlocks g f T)
  let w := v.map emb.toHom
  have cw : w.IsCycle := cv.map emb.injective
  have low := girth_le_walk w cw
  let K := w.support.tail.toFinset
  let X := T.toFinset
  let F := K.filter (fun b=>∀j : Fin 5,g.coord.symm (b,j)∈X)
  let off := X.filter (fun u=>g.block u∉K)
  have att (b) (bk : b∈K) : b∈shieldBlocks g f T := by
    have h := List.mem_toFinset.mp bk
    change b∈(v.map emb.toHom).support.tail at h
    rw [SimpleGraph.Walk.support_map,←List.map_tail] at h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact j.property
  have size : K.card=w.length := by
    rw [show K=w.support.tail.toFinset from rfl,List.toFinset_card_of_nodup cw.support_nodup,List.length_tail,SimpleGraph.Walk.length_support]
    omega
  have packed : 4*K.card+F.card+off.card≤T.length+1 := core_packing g hy nd leg stuck K att
  by_cases short : w.length+2<2*g.quotientGraph.girth
  case neg => left; omega
  right
  have crossed : (allowedCrossings g f X).card≤w.length+off.card := crossings_off_cycle g f X w cw short
  have hasPort (b) (bk : b∈K) : b∈X.image g.block := by
    obtain ⟨Q,z,r,t,bl⟩ := att b bk
    exact Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr ((reach_perm r.ordinary.reach).mem_iff.mp (List.mem_of_getLast? t)),bl⟩
  have gaps := gaps_on_region g X (K\F) (fun b hb=>hasPort b (Finset.mem_sdiff.mp hb).1) (by
    intro b hb
    obtain ⟨bk,bf⟩ := Finset.mem_sdiff.mp hb
    by_contra no
    push_neg at no
    exact bf (Finset.mem_filter.mpr ⟨bk,no⟩))
  have parts := Finset.card_sdiff_add_card_eq_card (show F⊆K from Finset.filter_subset _ _)
  obtain ⟨E,budget,cover⟩ := budget_with_surplus g simple f X
  have count : X.card≤T.length := T.toFinset_card_le
  exact ⟨E,by omega,fun u hu z hz arc clear=>cover u (List.mem_toFinset.mpr hu) z (List.mem_toFinset.mpr hz) arc clear⟩

/-- Every protected rooted segment with no allowed exterior contact satisfies
twice its length plus four at least nine times the quotient girth. -/
theorem nine_girth_density [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {f y : α} {T : List α} (hy : T.head?=some y) (nd : T.Nodup) (leg : EdgeChain e T)
    (long : 2≤T.length) (safe : ¬Uses T f (g.mate f)) (stuck : ¬UsableGrowth g f T) :
    9*g.quotientGraph.girth≤2*T.length+4 := by
  classical
  have basic : 4*g.quotientGraph.girth≤T.length := by
    by_contra! short
    exact stuck (protected_segment_before_four_girth g simple hy nd leg long safe short)
  rcases cycle_surplus_budget g simple hy nd leg long safe stuck with large|⟨E,budget,cover⟩
  · omega
  have spend := spares_within_budget g nd leg safe E cover
  have paid : g.quotientGraph.girth≤2*(spareEdges g f T).card := by
    by_contra! few
    exact stuck (surplus_forces_growth g simple nd leg long safe few)
  omega

/-- A protected return or the hole is guaranteed for the first contact
whenever twice the strict suffix length plus four is below nine girths. -/
theorem nine_girth_return [DecidableEq α] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) {A T : List α} {a b c y h f : α}
    (front : A.head?=some a) (back : A.getLast?=some b) (distinct : a≠b)
    (root : T.head?=some y) (long : 2≤T.length)
    (nd : (A++c::T).Nodup) (leg : EdgeChain e (A++c::T))
    (span : ∀x,x≠h → x∈A++c::T) (safe : ¬Uses (A++c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c=true)
    (short : 2*T.length+4<9*g.quotientGraph.girth) :
    ∃ Q z, ShieldRoot g f T Q ∧ Rooted (withoutEdge e f (g.mate f)) (A++c::T) (A++c::Q) ∧
      Q.getLast?=some z ∧ (withoutEdge e f (g.mate f) z h=true ∨
        ∃x∈A,withoutEdge e f (g.mate f) z x=true) := by
  have st : ¬Uses T f (g.mate f) := fun used => safe (by
    simpa [List.append_assoc] using CubicTrap.PentagonFactor.prefix_uses (A++[c]) used)
  apply rotated_return_of_usable g front back distinct root long nd leg span first
  by_contra stuck
  exact (Nat.not_le_of_lt short) (nine_girth_density g simple root
    (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
    (List.chain'_cons'.mp (List.chain'_append.mp leg).2.1).2 long st stuck)

end CubicTrap.PentagonFactor.CrossedContacts
#print axioms CubicTrap.PentagonFactor.CrossedContacts.cycle_surplus_budget
#print axioms CubicTrap.PentagonFactor.CrossedContacts.nine_girth_return
