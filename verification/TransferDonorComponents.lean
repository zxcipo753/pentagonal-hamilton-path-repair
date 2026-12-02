import TransferCatalogRepair
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange Alternating SharpRepair PentagonFactor RootMoves
open WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev vtx := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev param : ZMod 11 := 4
private abbrev G := adj param
private abbrev K := withoutEdge G f (mate param f)
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

def catalogueRow (i : Fin 10) := donorOrders[i.val]!
def rowNeighbours (i : Fin 10) : List (Fin 10) :=
  ![[0,1],[0,1,4],[2,3],[2,3,4],[1,3,4],[5,6,7],[5,6],[5,7,8],[7,8,9],[8,9]] i

/-- Complete physical right-move relation from every row, including
stationary moves. In particular there are no exits to unlisted lists. -/
theorem catalogue_moves (i : Fin 10) (Q : List (Vertex 11)) :
    (Q∈rightMoves G (catalogueRow i) ↔ ∃j∈rowNeighbours i, catalogueRow j=Q) ∧
    (Q∈rightMoves K (catalogueRow i) ↔ ∃j∈rowNeighbours i, catalogueRow j=Q) := by
  have table : ∀i : Fin 10, (rightMoves G (catalogueRow i)).toFinset =
      ((rowNeighbours i).map catalogueRow).toFinset ∧
      (rightMoves K (catalogueRow i)).toFinset = ((rowNeighbours i).map catalogueRow).toFinset := by
    decide +kernel
  constructor
  · simpa [List.mem_map] using (Finset.ext_iff.mp (table i).1 Q)
  · simpa [List.mem_map] using (Finset.ext_iff.mp (table i).2 Q)

private theorem stays {i : Fin 10} {Q} (run : Rooted G (catalogueRow i) Q) :
    ∃j : Fin 10, (i.val<5 ↔ j.val<5) ∧ catalogueRow j=Q := by
  induction run with
  | refl => exact ⟨i,Iff.rfl,rfl⟩
  | tail _ mv ih =>
    obtain ⟨j,old,rfl⟩:=ih
    obtain ⟨k,adjacent,rfl⟩:=((catalogue_moves j _).1).mp mv
    have stays : ∀j k : Fin 10, k∈rowNeighbours j → (j.val<5 ↔ k.val<5) := by decide
    exact ⟨k,old.trans (stays j k adjacent),rfl⟩

private def mid (i : Fin 10) : Fin 10 := ![1,4,3,4,4,7,5,7,7,8] i
private def hub (i : Fin 10) : Fin 10 := if i.val<5 then 4 else 7

/-- Root-fixed rotations yield exactly two components on the ten donor
orders. The classification holds with and without the matching-edge guard. -/
theorem row_components (i j : Fin 10) :
    (Rooted G (catalogueRow i) (catalogueRow j) ↔ (i.val<5 ↔ j.val<5)) ∧
    (Rooted K (catalogueRow i) (catalogueRow j) ↔ (i.val<5 ↔ j.val<5)) := by
  have forward (rn : Rooted G (catalogueRow i) (catalogueRow j)) : i.val<5 ↔ j.val<5 := by
    obtain ⟨k,same,eqv⟩:=stays rn
    have inject : ∀k j : Fin 10, catalogueRow k=catalogueRow j → k=j := by decide +kernel
    exact (inject _ _ eqv) ▸ same
  have backward (side : i.val<5 ↔ j.val<5) : Rooted K (catalogueRow i) (catalogueRow j) := by
    have directions : ∀k : Fin 10, mid k∈rowNeighbours k ∧ hub k∈rowNeighbours (mid k) ∧
        mid k∈rowNeighbours (hub k) ∧ k∈rowNeighbours (mid k) := by decide
    have step {a b : Fin 10} (near : b∈rowNeighbours a) :
        catalogueRow b∈rightMoves K (catalogueRow a) :=
      (catalogue_moves a _).2.mpr ⟨_,near,rfl⟩
    have toHub : Rooted K (catalogueRow i) (catalogueRow (hub i)) :=
      .tail (.tail .refl (step (directions i).1)) (step (directions i).2.1)
    have equality : hub i=hub j := by
      unfold hub
      by_cases hi : i.val<5
      · simp [hi,side.mp hi]
      · have hj : ¬j.val<5 := fun h => hi (side.mpr h)
        simp only [if_neg hi,if_neg hj]
    rw [equality] at toHub
    exact .tail (.tail toHub (step (directions j).2.2.1)) (step (directions j).2.2.2)
  have sub {a b : List (Vertex 11)} (run : Rooted K a b) : Rooted G a b :=
    run.change_relation (fun _ _ _ _ ed => withoutEdge_le _ _ _ ed)
  exact ⟨⟨forward,fun h => sub (backward h)⟩,⟨fun h => forward (sub h),backward⟩⟩

/-- The concrete donor cut used by the transfer has consecutive ports
18 and 19, followed later by the root partner 15. -/
def facingCut (P : List (Vertex 11)) : Bool :=
  let y := P.idxOf (vtx 18)
  P[y+1]?==some (vtx 19) && decide (y+1 < P.idxOf (vtx 15)) && P.contains (vtx 15)

theorem already_facing (i : Fin 10) : facingCut (catalogueRow i)=true ↔ i=0 ∨ i=4 ∨ i=7 := by
  exact (show ∀i : Fin 10, facingCut (catalogueRow i)=true ↔ i=0 ∨ i=4 ∨ i=7 by decide +kernel) i

/-- Three orders genuinely require two donor turns to orient this specified
cut, even when unprotected donor turns are allowed. -/
theorem two_turn_rows (i : Fin 10) :
    (i=2 ∨ i=6 ∨ i=9) ↔
      (facingCut (catalogueRow i)=false ∧
        ∀Q∈rightMoves G (catalogueRow i), facingCut Q=false) := by
  have cert : ∀i : Fin 10, (i=2 ∨ i=6 ∨ i=9) ↔
      facingCut (catalogueRow i)=false ∧
      ∀ j : Fin 10, j∈rowNeighbours i → facingCut (catalogueRow j)=false := by decide +kernel
  rw [cert]
  constructor
  · rintro ⟨off,next⟩
    refine ⟨off,?_⟩
    intro Q mv
    obtain ⟨j,member,rfl⟩:=(catalogue_moves i Q).1.mp mv
    exact next j member
  · rintro ⟨off,next⟩
    exact ⟨off,fun j nearby => next _ ((catalogue_moves i _).1.mpr ⟨j,nearby,rfl⟩)⟩

/-- All ten stitched paths retain both local normal forms. They already
use every matching colour, with witnesses common to all ten paths. -/
theorem catalogue_normal_five (i : Fin 10) :
    let P:=(catalogueRow i).reverse++vtx 76::before.drop 61
    ThroughHole (frame param) WrongWay110.A P ∧ ThroughMate (frame param) WrongWay110.B P ∧
    ∀t : Fin 5, ∃z : Vertex 11, z.2=t ∧ Uses P z (mate param z) := by
  let witness (t : Fin 5) : Vertex 11 := vtx (![0,6,2,33,29] t)
  have localShape : ∀k : Fin 10, let P:=(catalogueRow k).reverse++vtx 76::before.drop 61
      ThroughHole (frame param) WrongWay110.A P ∧ ThroughMate (frame param) WrongWay110.B P := by
    intro k
    dsimp only
    unfold ThroughHole ThroughMate MateForms.Pattern Uses IsEnd
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> intro t <;> revert k t <;> decide +kernel
  have colours : ∀k : Fin 10, ∀t : Fin 5, (witness t).2=t ∧
    s(witness t,mate param (witness t))∈edges ((catalogueRow k).reverse++vtx 76::before.drop 61) := by
    decide +kernel
  exact ⟨(localShape i).1,(localShape i).2,fun t => ⟨witness t,colours i t⟩⟩

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.catalogue_moves
#print axioms CubicTrap.HaarPentagon.Transfer110.row_components
#print axioms CubicTrap.HaarPentagon.Transfer110.two_turn_rows
#print axioms CubicTrap.HaarPentagon.Transfer110.catalogue_normal_five
