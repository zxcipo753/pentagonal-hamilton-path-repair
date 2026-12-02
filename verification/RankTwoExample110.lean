import AdverseSwitch110
import AdverseTailRank

namespace CubicTrap.HaarPentagon.RankTwoExample110
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor OriginalContact110 RootMoves
open PentagonFactor.ShieldPort
open WrongWay110 (h f)

set_option maxRecDepth 80000
set_option maxHeartbeats 70000000

/-- Physical vertex labels of a reverse-order path whose strict tail is bicyclic. -/
def labels : List Nat := [
  7, 87, 88, 89, 85, 86, 11, 12, 92, 91, 90, 94, 93,
  48, 49, 45, 46, 47, 72, 71, 51, 52, 77, 76, 75, 79,
  78, 33, 34, 30, 31, 32, 57, 56, 36, 37, 62, 61, 41,
  40, 44, 43, 42, 67, 66, 65, 69, 68, 23, 24, 20, 80,
  84, 83, 38, 39, 35, 95, 99, 98, 53, 54, 50, 55, 59,
  58, 13, 14, 10, 70, 74, 73, 28, 29, 25, 26, 27, 107,
  106, 105, 109, 108, 8, 9, 5, 6, 81, 82, 2, 3, 4,
  0, 60, 64, 63, 18, 19, 15, 16, 17, 97, 96, 21, 22,
  102, 103, 104, 100, 101]
def path : List (Vertex 11) := labels.map vtx
def leading := path.take 83
def tail := path.drop 86
def hostRim := frameRim (frame param) (vtx 76)
def seamRim := frameRim (frame param) (vtx 7)

/-- The path has four matching colours and the reverse order at the shield endpoint. -/
theorem adverse_path :
    path.Nodup ∧ EdgeChain G path ∧ (∀v : Vertex 11,v∈path ↔ v≠h) ∧
    ThroughHole (frame param) WrongWay110.A path ∧ ThroughMate (frame param) WrongWay110.B path ∧
    (∀c : Fin 5,path.any (fun x=>x.2==c && decide (s(x,mate param x)∈edges path))=decide (c≠4)) ∧
    ¬Uses path f (mate param f) ∧ hostRim.f 3=f ∧ mate param (hostRim.f 0)=h ∧
    mate param f=seamRim.f 2 ∧ leading.head?=some (seamRim.f 0) ∧
    leading.getLast?=some (seamRim.f 1) ∧
    path=leading++seamRim.f 2::seamRim.f 3::seamRim.f 4::tail ∧ tail.length=23 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · change path.Chain' _; decide +kernel
  · decide +kernel
  · unfold ThroughHole Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · unfold ThroughMate MateForms.Pattern Uses IsEnd
    refine ⟨?_,?_,?_⟩ <;> decide +kernel
  · decide +kernel
  · unfold Uses; decide +kernel
  all_goals decide +kernel

private abbrev protectedAdj := withoutEdge G f (mate param f)
private def first := commit path false (vtx 26)
private def second := commit first true (vtx 8)

/-- Two protected rotations, on opposite ends, expose the outer partner. -/
theorem expose_outer :
    Pivot protectedAdj path (vtx 101) (vtx 26) (vtx 27) first ∧
    Pivot protectedAdj first.reverse (vtx 7) (vtx 8) (vtx 9) second.reverse ∧
    Rotations protectedAdj 2 path second ∧ second.head?=some (mate param f) := by
  have r : Pivot protectedAdj path (vtx 101) (vtx 26) (vtx 27) first :=
    ⟨by decide +kernel,by decide +kernel,path.take 75,path.drop 77,by decide +kernel,by decide +kernel⟩
  have l : Pivot protectedAdj first.reverse (vtx 7) (vtx 8) (vtx 9) second.reverse :=
    ⟨by decide +kernel,by decide +kernel,first.reverse.take 6,first.reverse.drop 8,by decide +kernel,by decide +kernel⟩
  exact ⟨r,l,by simpa using Rotations.left (Rotations.right .start r.move) l.move,by decide +kernel⟩

theorem complete : HoleSubdivision.HoleGraph.ExchangeRepair (graph param) h 2 path := by
  obtain ⟨nd,law,span,_,_,_,safe,ff,center,_⟩ := adverse_path
  apply ShieldEndpoint.reached_outer_completes (graph param) (frame param) (fun _ _=>Iff.rfl)
    hostRim center (i:=3) (.inr rfl) nd law span (by simpa only [ff] using safe)
    (by simpa only [ff] using expose_outer.2.2.1.reach)
  exact .inl (by simpa only [ff] using expose_outer.2.2.2)

abbrev qgraph := (frame param).quotientGraph
private def blockOf (j : Nat) : Block 11 := (vtx (5*j)).1
def seven : Finset (Block 11) := ([0,3,4,12,16,19,20].map blockOf).toFinset

/-- The strict tail occupies exactly these seven physically labelled quotient blocks. -/
theorem occupied : tailOccupancy (frame param) tail=↑seven := by
  have calcList : (tail.map (frame param).block).toFinset=seven := by decide +kernel
  ext x
  change (∃v∈tail,(frame param).block v=x) ↔ x∈seven
  rw [←calcList,List.mem_toFinset,List.mem_map]

private def quotientDec (a b : Block 11) : Decidable (qgraph.Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross param a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross param z c) hu.symm).trans hc⟩⟩

/-- The induced quotient has seven vertices and eight edges, hence rank two. -/
theorem exact_counts :
    let O := tailOccupancy (frame param) tail
    Nat.card O=7 ∧ Nat.card (qgraph.induce O).edgeSet=8 := by
  dsimp only
  rw [occupied]
  letI : DecidableRel qgraph.Adj := quotientDec
  letI : DecidableRel (qgraph.induce (↑seven : Set (Block 11))).Adj :=
    fun a b=>quotientDec a.val b.val
  constructor
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x // x ∈ seven}=7
    rw [Fintype.card_coe]
    decide +kernel
  · rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    decide +kernel

end CubicTrap.HaarPentagon.RankTwoExample110
#print axioms CubicTrap.HaarPentagon.RankTwoExample110.adverse_path
#print axioms CubicTrap.HaarPentagon.RankTwoExample110.exact_counts

#print axioms CubicTrap.HaarPentagon.RankTwoExample110.complete
