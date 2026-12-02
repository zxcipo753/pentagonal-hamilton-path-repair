import LongTailSlack
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace CubicTrap.PentagonFactor.ShieldPort
open private CubicTrap.PentagonFactor.CrossedContacts.short_cycle_edges from LongTailSlack
open private CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk from LongTailEquality
variable {α ι : Type} {e : α → α → Bool}

/-- On a chordless short cycle, at most two matching ports of a block
can send their mates to blocks of the cycle. -/
private theorem exterior_mate [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {i b : ι} (w : g.quotientGraph.Walk i i) (cy : w.IsCycle)
    (short : w.length+2<2*g.quotientGraph.girth) (on : b∈w.support.tail)
    (F : Fin 3 ↪ α) (atB : ∀j,g.block (F j)=b) :
    ∃j,g.block (g.mate (F j))∉w.support.tail := by
  classical
  letI := Fintype.ofFinite ι
  by_contra! allOn
  let V := (w.toSubgraph.neighborSet b).toFinset
  have hb := List.mem_of_mem_tail on
  have size : V.card=2 := by
    rw [←Set.ncard_eq_toFinset_card']
    exact cy.ncard_neighborSet_toSubgraph_eq_two hb
  have inside (j : Fin 3) : g.block (g.mate (F j))∈V := by
    apply Set.mem_toFinset.mpr
    have edge : g.quotientGraph.Adj b (g.block (g.mate (F j))) := ⟨F j,atB j,rfl⟩
    exact w.mem_edges_toSubgraph.mpr (CubicTrap.PentagonFactor.CrossedContacts.short_cycle_edges
      g.quotientGraph w cy short hb (allOn j) edge)
  let tag (j : Fin 3) : V := ⟨_,inside j⟩
  have inj : Function.Injective tag := fun a b eqv=>F.injective (simple _ _ ((atB a).trans (atB b).symm)
    (congrArg Subtype.val eqv))
  have bound := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_fin,Fintype.card_coe,size] at bound
  omega

/-- Each designated cycle block contributes five ports. A distinct
additional port is charged to every member of B, even when several
exterior ports are located in the same pentagon. -/
private theorem pack_ports (g : Frame α ι e) {i : ι}
    (w : g.quotientGraph.Walk i i) (cy : w.IsCycle) (h : α) (R : List α)
    (full : ∀b∈w.support.tail,∀x,g.block x=b → x≠h → x∈R)
    (B : Finset ι)
    (extra : ∀b∈B,∃x,x∈R ∧ g.block (g.mate x)=b ∧ g.block x∉w.support.tail) :
    5*w.length+B.card≤R.length+1 := by
  classical
  let C := w.support.tail.toFinset
  have len : C.card=w.length := by
    rw [show C=w.support.tail.toFinset from rfl,List.toFinset_card_of_nodup cy.support_nodup,
      List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel]
  let X := (h::R).toFinset
  let body (p : C × Fin 5) := g.coord.symm (p.1.val,p.2)
  have blockBody (p : C × Fin 5) : g.block (body p)=p.1.val :=
    congrArg Prod.fst (g.coord.apply_symm_apply _)
  have bodyMem (p : C × Fin 5) : body p∈X := List.mem_toFinset.mpr (List.mem_cons.mpr
    (or_iff_not_imp_left.mpr (full _ (List.mem_toFinset.mp p.1.property) _ (blockBody p))))
  let ext (b : B) := Classical.choose (extra b.val b.property)
  have spec (b : B) : ext b∈R ∧ g.block (g.mate (ext b))=b.val ∧
      g.block (ext b)∉w.support.tail := Classical.choose_spec (extra b.val b.property)
  let send : (C × Fin 5) ⊕ B → X := Sum.elim (fun p=>⟨body p,bodyMem p⟩)
    (fun b=>⟨ext b,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (spec b).1)⟩)
  have diff (p : C × Fin 5) (b : B) : body p≠ext b := by
    intro eqv
    exact (spec b).2.2 ((congrArg g.block eqv).symm ▸
      ((blockBody p).symm ▸ List.mem_toFinset.mp p.1.property))
  have inj : Function.Injective send := by
    rintro (p|b) (q|c) hv
    · have eqv := g.coord.symm.injective (show body p=body q from congrArg Subtype.val hv)
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst eqv))
        (congrArg (fun t : ι × Fin 5=>t.2) eqv))
    · exact (diff p c (congrArg Subtype.val hv)).elim
    · exact (diff q b (congrArg Subtype.val hv).symm).elim
    · have eqv : ext b=ext c := congrArg Subtype.val hv
      exact congrArg Sum.inr (Subtype.ext ((spec b).2.1.symm.trans ((congrArg
        (fun x=>g.block (g.mate x)) eqv).trans (spec c).2.1)))
  have bound := Fintype.card_le_of_injective send inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,len] at bound
  have cap : X.card≤R.length+1 := (h::R).toFinset_card_le
  omega

/-- The branch count on a cycle shorter than twice the girth minus two.
The three port witnesses are labelled and their mates belong to R. -/
theorem short_branch_cycle_count [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {i : ι} (w : g.quotientGraph.Walk i i) (cy : w.IsCycle) (h : α) (R : List α)
    (short : w.length+2<2*g.quotientGraph.girth)
    (full : ∀b∈w.support.tail,∀x,g.block x=b → x≠h → x∈R)
    (B : Finset ι) (on : ∀b∈B,b∈w.support.tail)
    (branches : ∀b∈B,∃F : Fin 3 ↪ α,∀j,g.block (F j)=b ∧ g.mate (F j)∈R) :
    5*w.length+B.card≤R.length+1 := by
  apply pack_ports g w cy h R full B
  intro b hb
  obtain ⟨F,edges⟩ := branches b hb
  obtain ⟨j,out⟩ := exterior_mate g simple w cy short (on b hb) F (fun j=>(edges j).1)
  exact ⟨g.mate (F j),(edges j).2,by rw [g.invol]; exact (edges j).1,out⟩

/-- If at most two cycle blocks lack three matching arrivals in the tail,
then the tail has at least six times the quotient girth minus three vertices. -/
theorem branch_cycle_count [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    {i : ι} (w : g.quotientGraph.Walk i i) (cy : w.IsCycle) (h : α) (R : List α)
    (b₁ b₂ : ι) (full : ∀b∈w.support.tail,∀x,g.block x=b → x≠h → x∈R)
    (branches : ∀b∈w.support.tail,b≠b₁ → b≠b₂ →
      ∃F : Fin 3 ↪ α,∀j,g.block (F j)=b ∧ g.mate (F j)∈R) :
    6*g.quotientGraph.girth≤R.length+3 := by
  classical
  have low := CubicTrap.PentagonFactor.CrossedContacts.girth_le_walk w cy
  by_cases short : w.length+2<2*g.quotientGraph.girth
  · let C := w.support.tail.toFinset
    let D : Finset ι := {b₁,b₂}
    let B := C\D
    have len : C.card=w.length := by
      rw [show C=w.support.tail.toFinset from rfl,List.toFinset_card_of_nodup cy.support_nodup,
        List.length_tail,SimpleGraph.Walk.length_support,Nat.add_sub_cancel]
    have on (b) (hb : b∈B) : b∈w.support.tail := List.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1
    have result := short_branch_cycle_count g simple w cy h R short full B on (fun b hb=>by
      have off := (Finset.mem_sdiff.mp hb).2
      simp only [D,Finset.mem_insert,Finset.mem_singleton,not_or] at off
      exact branches b (on b hb) off.1 off.2)
    have allC : C⊆B∪D := by
      intro b hb
      by_cases inside : b∈D
      · exact Finset.mem_union_right _ inside
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb,inside⟩)
    have adjust := (Finset.card_le_card allC).trans (Finset.card_union_le B D)
    have two : D.card≤2 := (Finset.card_insert_le ..).trans (by simp)
    omega
  · have base := pack_ports g w cy h R full ∅ (by simp)
    simp only [Finset.card_empty,Nat.add_zero] at base
    have three := cy.three_le_length
    omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.short_branch_cycle_count
#print axioms CubicTrap.PentagonFactor.ShieldPort.branch_cycle_count
