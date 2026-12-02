import DenseElevenRows
import DenseChartGeometry
import PentEscapeFrame
import AdverseTailRank

namespace CubicTrap.HaarPentagon.DenseEleven.Listed
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor ElevenAtlas ElevenAtlasCoverage OriginalContact110
open PentagonFactor.ShieldPort

private abbrev multiplier (r : Nat) : ZMod 11 := r
def vertices (entry : Nat × Nat) : List (Vertex 11) := (unpack 109 entry.1).map vtx
private def prefixLen (entry : Nat × Nat) := (unpack 109 entry.1).idxOf 2
def front (entry : Nat × Nat) := (vertices entry).take (prefixLen entry)
def tail (entry : Nat × Nat) := (vertices entry).drop (prefixLen entry+3)
private def outer (r : Nat) := frameRim (frame (multiplier r)) (vtx 0)
private def inner (r hh : Nat) := frameRim (frame (multiplier r)) ((mate (multiplier r) (vtx 2)).1,(hh : Fin 5))
private def far (hh : Nat) : Fin 5 := if hh=0 then 2 else 3

/-- Genuine physical and adverse-order conditions for a stored directed order. -/
def Genuine (r hh e : Nat) (entry : Nat × Nat) : Prop :=
  let s:=multiplier r
  let P:=vertices entry
  let H:=inner r hh
  let D:=outer r
  let i:=far hh
  let h:=atlasHole s hh
  P.Nodup ∧ P.Chain' (fun x y=>adj s x y=true) ∧ (∀v : Vertex 11,v∈P ↔ v≠h) ∧
  (front entry).head?=some (D.f 0) ∧ (front entry).getLast?=some (D.f 1) ∧
  P=front entry++D.f 2::D.f 3::D.f 4::tail entry ∧ tail entry≠[] ∧
  mate s (H.f 0)=h ∧ (i=2 ∨ i=3) ∧ mate s (H.f i)=D.f 2 ∧
  ¬Uses P (H.f i) (D.f 2) ∧ P.getLast?.map (fun x=>x.2.val)=some e ∧ Dense P

private instance (r hh e : Nat) (u : Nat × Nat) : Decidable (Genuine r hh e u) := by
  unfold Genuine Uses Dense
  dsimp only
  repeat' apply instDecidableAnd

def casesAt : List (Nat × Nat) := [0,4].flatMap fun hh=>(List.range 5).map fun e=>(hh,e)

private def allGenuine (r : Nat) :=
  (casesAt).all fun (hh,e)=> (rows r hh e).all fun z=>decide (Genuine r hh e z)

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def occupied (r : Nat) (u : Nat × Nat) : Finset (Block 11) :=
  ((tail u).map (frame (multiplier r)).block).toFinset
private abbrev quotient (r : Nat) := (frame (multiplier r)).quotientGraph
private def adjDec (r : Nat) (a b : Block 11) : Decidable ((quotient r).Adj a b) :=
  decidable_of_iff (∃c : Fin 5,cross (multiplier r) a c=b) ⟨fun ⟨c,hc⟩=>⟨(a,c),rfl,hc⟩,
    fun ⟨⟨_,c⟩,hu,hc⟩=>⟨c,(congrArg (fun z=>cross (multiplier r) z c) hu.symm).trans hc⟩⟩

/-- Cycle rank of the quotient induced by the occupied strict-tail blocks. -/
def strictRank (r : Nat) (u : Nat × Nat) : Nat :=
  let S:=occupied r u
  letI : DecidableRel (quotient r).Adj := adjDec r
  letI : DecidableRel ((quotient r).induce (↑S : Set (Block 11))).Adj :=
    fun a b=>adjDec r a.val b.val
  ((quotient r).induce (↑S : Set (Block 11))).edgeFinset.card+1-S.card

theorem rank_spec (r : Nat) (u : Nat × Nat) :
    let O:=tailOccupancy (frame (multiplier r)) (tail u)
    strictRank r u=Nat.card ((quotient r).induce O).edgeSet+1-Nat.card O := by
  intro O
  have eqv : O=↑(occupied r u) := by
    ext x
    change (∃v∈tail u, (frame (multiplier r)).block v=x) ↔ x∈occupied r u
    simp only [occupied,List.mem_toFinset,List.mem_map]
  rw [eqv]
  let S:=occupied r u
  letI : DecidableRel (quotient r).Adj := adjDec r
  letI : DecidableRel ((quotient r).induce (↑S : Set (Block 11))).Adj :=
    fun a b=>adjDec r a.val b.val
  change _=Nat.card ((quotient r).induce (↑S : Set (Block 11))).edgeSet+1-
    Nat.card (↑S : Set (Block 11))
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  change _= _+1-Fintype.card {x // x∈S}
  rw [Fintype.card_coe]
  rfl



end CubicTrap.HaarPentagon.DenseEleven.Listed
