import CrossedTerminalExchange
import ElevenAtlasReplay
import PrimeTricyclicRepair

namespace CubicTrap.HaarPentagon.CrossedWitness110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open ElevenAtlas PentagonFactor.ShieldPort
set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

private abbrev r : ZMod 11 := 3
def labels : List Nat := [
  0, 60, 64, 44, 43, 42, 41, 56, 57, 12, 13, 14, 89,
  85, 25, 26, 96, 95, 35, 39, 38, 63, 62, 61, 46, 47,
  92, 93, 94, 90, 91, 21, 22, 23, 103, 102, 101, 100, 104,
  29, 28, 27, 72, 71, 1, 2, 3, 4, 79, 78, 77, 76,
  75, 15, 19, 18, 17, 16, 86, 87, 88, 8, 9, 84, 83,
  82, 37, 36, 106, 105, 45, 49, 48, 73, 74, 70, 10, 11,
  81, 80, 20, 24, 99, 98, 97, 52, 53, 54, 50, 51, 66,
  67, 68, 69, 65, 5, 6, 7, 107, 108, 109, 34, 30, 31,
  32, 33, 58, 59, 55]
def path := labels.map vtx
def front := path.take 45
def tail := path.drop 48
def outerRim := frameRim (frame r) (vtx 0)
def innerRim := frameRim (frame r) ((mate r (vtx 2)).1,0)

/-- An adverse five-colour order with the unoccupied vertex labelled 40. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain (adj r) path ∧ (∀v : Vertex 11,v∈path ↔ v≠atlasHole r 0) ∧
    front.head?=some (outerRim.f 0) ∧ front.getLast?=some (outerRim.f 1) ∧
    path=front++outerRim.f 2::outerRim.f 3::outerRim.f 4::tail ∧ tail.length=61 ∧
    mate r (innerRim.f 0)=atlasHole r 0 ∧ mate r (innerRim.f 2)=outerRim.f 2 ∧
    ¬Uses path (innerRim.f 2) (outerRim.f 2) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  all_goals first | decide +kernel | unfold Uses; decide +kernel


theorem multiplier_order : orderOf (3 : ZMod 11)=5 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem full_palette : ∀c : Fin 5,∃x : Vertex 11,x.2=c ∧ Uses path x (mate r x) := by
  unfold Uses
  decide +kernel

private def A := path.take 7
private def B := (path.drop 8).take 39
private def C := path.drop 48
def target := C++vtx 56::(B++vtx 4::A)

/-- Swapping the two outer intervals exposes 41 directly, and the same
target is reachable using both ends in three rotations. -/
theorem one_exchange : Rotations (adj r) 3 path target ∧ AtMost 2 path target ∧
    target.head?=some (vtx 79) ∧ target.getLast?=some (vtx 41) ∧ adj r (vtx 41) (atlasHole r 0)=true := by
  have shape : path=A++vtx 56::(B++vtx 4::C) := by decide +kernel
  obtain ⟨turns,ex,lh,rt,_⟩ := PortApproach.crossed_terminals
    (show A.head?=some (vtx 0) by decide +kernel)
    (show C.getLast?=some (vtx 55) by decide +kernel)
    (show A.getLast?=some (vtx 41) by decide +kernel)
    (show C.head?=some (vtx 79) by decide +kernel)
    (show B.getLast?=some (vtx 3) by decide +kernel)
    (show adj r (vtx 0) (vtx 4)=true by decide)
    (show adj r (vtx 55) (vtx 56)=true by decide)
    (show adj r (vtx 3) (vtx 4)=true by decide)
  exact ⟨shape.symm ▸ turns,shape.symm ▸ ex,lh,rt,by decide⟩

/-- The first two rotations of the crossing already expose a neighbour. -/
theorem two_rotations : ∃n≤2,∃Q z,Rotations (adj r) n path Q ∧
    IsEnd Q z ∧ adj r z (atlasHole r 0)=true :=
  verify_sound (P:=labels) (code:=10430) (by decide +kernel)

private def unexposed (P : List (Vertex 11)) : Bool :=
  !(P.head?.any (fun v=>adj r v (atlasHole r 0)) || P.getLast?.any (fun v=>adj r v (atlasHole r 0)))

private theorem no_one_turn : unexposed path=true ∧
    ((rightMoves (adj r) path) ++ (rightMoves (adj r) path.reverse).map List.reverse).all unexposed=true := by
  decide +kernel

/-- No zero- or one-rotation order exposes the hole, so the two-turn
certificate realizes the exact rotation-only distance. -/
theorem rotation_lower_bound {n : Nat} {Q : List (Vertex 11)} (run : Rotations (adj r) n path Q)
    {z : Vertex 11} (tip : IsEnd Q z) (hit : adj r z (atlasHole r 0)=true) : 2≤n := by
  by_contra short
  have shape : n=0 ∨ n=1 := by omega
  have safe : unexposed Q=true := by
    rcases shape with rfl|rfl
    · cases run; exact no_one_turn.1
    · cases run with
      | right init mv =>
        cases init
        exact List.all_eq_true.mp no_one_turn.2 _ (List.mem_append_left _ mv)
      | left init mv =>
        cases init
        exact List.all_eq_true.mp no_one_turn.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mv,rfl⟩))
  rcases tip with hd|tl
  · simp [unexposed,hd,hit] at safe
  · simp [unexposed,tl,hit] at safe

abbrev qgraph := (frame r).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def occupiedBlocks : Finset (Block 11) := ([1, 2, 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21].map blockOf).toFinset

/-- The strict tail occupies exactly the listed quotient blocks. -/
theorem occupied : tailOccupancy (frame r) tail=↑occupiedBlocks := by
  have calcList : (tail.map (frame r).block).toFinset=occupiedBlocks := by decide +kernel
  ext x
  change (∃v∈tail,(frame r).block v=x) ↔ x∈occupiedBlocks
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross r a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross r z c) hu.symm).trans hc⟩⟩

/-- The connected strict-tail quotient has 16 vertices and 30 edges, hence cycle rank 15. -/
theorem exact_counts :
    let O := tailOccupancy (frame r) tail
    Nat.card O=16 ∧ Nat.card (qgraph.induce O).edgeSet=30 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑occupiedBlocks : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ occupiedBlocks}=16
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel


end CubicTrap.HaarPentagon.CrossedWitness110
#print axioms CubicTrap.HaarPentagon.CrossedWitness110.exact_counts
#print axioms CubicTrap.HaarPentagon.CrossedWitness110.one_exchange
#print axioms CubicTrap.HaarPentagon.CrossedWitness110.two_rotations
#print axioms CubicTrap.HaarPentagon.CrossedWitness110.rotation_lower_bound
