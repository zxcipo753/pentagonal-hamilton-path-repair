import UnicyclicContactData
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace CubicTrap.HaarPentagon.UnicyclicContact110

open PentagonFactor OriginalContact110
open Transfer110 (targets)

private abbrev F := frame param
private abbrev B := Block 11

/-- Count the ports occupied in the block rather than enumerate injections
into the whole 110-vertex graph. -/
private theorem four_iff (A : List OriginalContact110.V) (b : B) :
    FourIn F A b ↔ 4≤Fintype.card {i : Fin 5 // (b,i)∈A} := by
  constructor
  · rintro ⟨w,hw⟩
    have aligned (i : Fin 4) : (w i).1=b := (hw i).2
    let pick (i : Fin 4) : {i : Fin 5 // (b,i)∈A} :=
      ⟨(w i).2,by simpa only [←aligned i,Prod.mk.eta] using (hw i).1⟩
    have inj : Function.Injective pick := by
      intro i j eqv
      exact w.injective (Prod.ext ((aligned i).trans (aligned j).symm) (congrArg Subtype.val eqv))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick inj
  · intro h
    let lift (i : Fin 4) := (Fintype.equivFin {j : Fin 5 // (b,j)∈A}).symm (Fin.castLE h i)
    let w (i : Fin 4) : OriginalContact110.V := (b,(lift i).val)
    have inj : Function.Injective w := by
      intro i j eqv
      have eql : lift i=lift j := Subtype.ext (congrArg Prod.snd eqv)
      exact Fin.ext (congrArg (fun a : Fin (Fintype.card {j : Fin 5 // (b,j)∈A})=>a.val)
        ((Fintype.equivFin _).symm.injective eql))
    exact ⟨⟨w,inj⟩,fun i=>⟨(lift i).property,rfl⟩⟩

private def support (right : Bool) := if right then R else L
private def root (right : Bool) := if right then vtx 77 else vtx 75

/-- The exact eligible, non-target blocks on the two supports. -/
def blocks : Bool → Finset B
  | false => {(false,4),(false,5),(false,6),(false,7),(true,8),(true,10)}
  | true => {(false,0),(false,2),(false,8),(false,9),(false,10),(true,3),(true,6),(true,7)}

private def region (side : Bool) :=
  denseComplement F (support side) (root side) (↑targets)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem exact_blocks (side : Bool) : region side=↑(blocks side) := by
  ext b
  change (b=(root side).1 ∨ FourIn F (support side) b) ∧ b∉targets ↔ b∈blocks side
  rw [four_iff]
  revert side b
  decide +kernel

private instance adjDec : DecidableRel F.quotientGraph.Adj := fun a b=>
  decidable_of_iff (∃i : Fin 5, cross param a i=b) ⟨
    fun ⟨i,hi⟩=>⟨(a,i),rfl,hi⟩,
    fun ⟨⟨c,i⟩,hc,hi⟩=>⟨i,(show c=a from hc) ▸ hi⟩⟩

private abbrev induced (side : Bool) := F.quotientGraph.induce (blocks side : Set B)
private def branchRoot (side : Bool) : (blocks side : Set B) :=
  ⟨if side then (true,3) else (true,8),by cases side <;> decide⟩
private def cutA (side : Bool) : (blocks side : Set B) :=
  ⟨if side then (false,9) else (false,7),by cases side <;> decide⟩
private def cutB (side : Bool) : (blocks side : Set B) :=
  ⟨if side then (true,7) else (true,10),by cases side <;> decide⟩
private abbrev cutGraph (side : Bool) := (induced side).deleteEdges {s(cutA side,cutB side)}

private instance cutDec (side : Bool) : DecidableRel (cutGraph side).Adj := fun x y=>
  decidable_of_iff ((induced side).Adj x y ∧ s(x,y)≠s(cutA side,cutB side))
    (by simp only [cutGraph,SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff])

private def height (side : Bool) (v : (blocks side : Set B)) : Nat :=
  if v=branchRoot side then 0 else
  if side then
    (if v.val=(false,8) then 3 else if v.val=(true,6) ∨ v.val=(true,7) then 2 else 1)
  else
    (if v.val=(false,6) then 3 else if v.val=(true,10) then 2 else 1)

/-- Strict descent to a root certifies connectivity without enumerating walks. -/
private theorem connected_of_height {β : Type} (H : SimpleGraph β) (o : β) (d : β→Nat)
    (drop : ∀v, v≠o → ∃u, H.Adj u v ∧ d u<d v) : H.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨o,fun v=>?_⟩
  suffices all : ∀n v, d v=n → H.Reachable o v from all _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w eqv
    by_cases isRoot : w=o
    · subst w; exact SimpleGraph.Reachable.refl _
    · obtain ⟨u,edge,short⟩:=drop w isRoot
      exact (ih _ (eqv ▸ short) u rfl).trans edge.reachable

private theorem parent_table (side : Bool) :
    ∀v, v≠branchRoot side → ∃u, (cutGraph side).Adj u v ∧ height side u<height side v := by
  cases side <;> decide +kernel

private theorem tree_after_cut (side : Bool) : (cutGraph side).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_of_height _ _ _ (parent_table side),?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  cases side <;> decide +kernel

/-- Both actual eligible induced subgraphs are connected, have equally many
vertices and edges, and become trees after deleting the indicated square edge. -/
theorem unicyclic_both (side : Bool) :
    (F.quotientGraph.induce (region side)).Connected ∧
    Nat.card (F.quotientGraph.induce (region side)).edgeSet = Nat.card (region side) ∧
    Nat.card (region side)=(if side then 8 else 6) ∧
    (induced side).Adj (cutA side) (cutB side) ∧ (cutGraph side).IsTree := by
  rw [exact_blocks]
  have lower : ∀v, v≠branchRoot side → ∃u, (induced side).Adj u v ∧ height side u<height side v := by
    intro v away
    obtain ⟨u,ed,lt⟩:=parent_table side v away
    exact ⟨u,ed.1,lt⟩
  refine ⟨connected_of_height _ _ _ lower,?_,?_,?_,tree_after_cut side⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    cases side <;> decide +kernel
  · rw [Nat.card_eq_fintype_card]
    cases side <;> decide +kernel
  · cases side <;> decide +kernel

/-- Cyclic order of the four blocks on each residual square. -/
def residualSquare : Bool → Fin 4 → B
  | false => ![(false,5),(true,8),(false,7),(true,10)]
  | true => ![(false,2),(true,3),(false,9),(true,7)]

theorem square_in_region (side : Bool) :
    Function.Injective (residualSquare side) ∧
    (∀i, residualSquare side i∈region side ∧
      F.quotientGraph.Adj (residualSquare side i) (residualSquare side (i+1))) ∧
    (cutA side).val=residualSquare side 2 ∧ (cutB side).val=residualSquare side 3 := by
  rw [exact_blocks]
  cases side <;> decide +kernel

private theorem perm_region {P Q : List OriginalContact110.V} (perm : P.Perm Q)
    (r : OriginalContact110.V) :
    denseComplement F P r (↑targets)=denseComplement F Q r (↑targets) := by
  have occ (b : B) : FourIn F P b ↔ FourIn F Q b := by
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,fun i=>⟨perm.mem_iff.mp (hw i).1,(hw i).2⟩⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,fun i=>⟨perm.mem_iff.mpr (hw i).1,(hw i).2⟩⟩
  exact Set.ext (fun b=>by simp only [denseComplement,Set.mem_setOf_eq,occ])

/-- The two induced graphs and their cycles are unchanged across all six
original four-colour orderings of these supports. -/
theorem all_residual_regions (i : Fin 3) (j : Fin 2) :
    denseComplement F ((donors i).map vtx) (vtx 75) (↑targets)=region false ∧
    denseComplement F ((receivers j).map vtx) (vtx 77) (↑targets)=region true := by
  have pl : ∀i, ((donors i).map vtx).Perm L := by decide +kernel
  have pr : ∀j, ((receivers j).map vtx).Perm R := by decide +kernel
  exact ⟨perm_region (pl i) _,perm_region (pr j) _⟩

end CubicTrap.HaarPentagon.UnicyclicContact110
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.exact_blocks
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.unicyclic_both
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.square_in_region
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.all_residual_regions
