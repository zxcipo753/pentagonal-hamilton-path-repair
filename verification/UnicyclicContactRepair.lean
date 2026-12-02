import UnicyclicContactData
import OriginalContactOrders
import OriginalContactTargets
namespace CubicTrap.HaarPentagon.UnicyclicContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor NatPathCheck
open OriginalContact110
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.OriginalContact110.catalogue_mem from OriginalContactOrders
open private CubicTrap.HaarPentagon.OriginalContact110.moveOK CubicTrap.HaarPentagon.OriginalContact110.one
  CubicTrap.HaarPentagon.OriginalContact110.verifies CubicTrap.HaarPentagon.OriginalContact110.replay from OriginalContactReplay
set_option maxRecDepth 80000
set_option maxHeartbeats 90000000

def leftOrder (i : Fin 3) := (donors i).map vtx
def rightOrder (j : Fin 2) := (receivers j).map vtx

theorem six_orders {U W : List (Vertex 11)} (pu : U.Perm L) (pr : W.Perm R)
    (hu : U.head?=some (vtx 75)) (hr : W.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lr : EdgeChain fourEdge W) :
    (∃i, U=leftOrder i) ∧ ∃j, W=rightOrder j := by
  have a:=CubicTrap.HaarPentagon.OriginalContact110.catalogue_mem U L leftNbr fourEdge leftPool 75 48
    (List.ofFn donors) pu hu lu (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b:=CubicTrap.HaarPentagon.OriginalContact110.catalogue_mem W R rightNbr fourEdge rightPool 77 58
    (List.ofFn receivers) pr hr lr (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have inv : ∀v : (Vertex 11), vtx (lab v)=v := by decide +kernel
  obtain ⟨i,eqi⟩:=List.mem_ofFn.mp a
  obtain ⟨j,eqj⟩:=List.mem_ofFn.mp b
  exact ⟨⟨i,by simpa [leftOrder,List.map_map,Function.comp_def,inv] using congrArg (List.map vtx) eqi.symm⟩,
    ⟨j,by simpa [rightOrder,List.map_map,Function.comp_def,inv] using congrArg (List.map vtx) eqj.symm⟩⟩

private def init (s : Witness) := assemble (leftOrder s.i) (rightOrder s.j)
private def splitOrder (s : Witness) := commit (init s) s.left (vtx s.q)
private def result (s : Witness) := s.close.foldl step (splitOrder s)
private def extended (s : Witness) := h::(if s.flip then (result s).reverse else result s)
private def targetSteps (s : Witness) (two : Bool) := if two then s.two else s.zero
private def entriesFor (i : Fin 3) (j : Fin 2) (left : Bool) :=
  ((List.finRange 10).filter (fun k => (plan k).i==i && (plan k).j==j && (plan k).left==left)).map
    (fun k => vtx (plan k).q)

private theorem which {i : Fin 3} {j : Fin 2} {left : Bool} {q : (Vertex 11)}
    (hit : touch (leftOrder i) (rightOrder j) left q) :
    ∃k, (plan k).i=i ∧ (plan k).j=j ∧ (plan k).left=left ∧ vtx (plan k).q=q := by
  obtain ⟨own,z,last,ed⟩:=hit
  have tab : ∀i j left, ((tipArm (rightOrder j) (leftOrder i) left).filter
    (fun q => (tipArm (leftOrder i) (rightOrder j) left).getLast?.any (fun z => G z q))).Perm
    (entriesFor i j left) := by decide +kernel
  have found := (tab i j left).mem_iff.mp (List.mem_filter.mpr ⟨own,by
    simp [show (tipArm (leftOrder i) (rightOrder j) left).getLast?=some z from last,ed]⟩)
  obtain ⟨k,hk,eqv⟩:=List.mem_map.mp found
  have keys:=(List.mem_filter.mp hk).2
  simp only [Bool.and_eq_true,beq_iff_eq] at keys
  exact ⟨k,keys.1.1,keys.1.2,keys.2,eqv⟩

private theorem valid (k : Fin 10) : let s:=plan k
    (tipArm (leftOrder s.i) (rightOrder s.j) s.left).getLast?=some (vtx s.z) ∧
    CubicTrap.HaarPentagon.OriginalContact110.moveOK (init s) (splitOrder s) s.left=true ∧
    preserve (vtx s.z) (vtx s.q) (splitOrder s) ∧ s.close.length≤5 ∧
    CubicTrap.HaarPentagon.OriginalContact110.verifies (vtx s.z) (vtx s.q) (splitOrder s) s.close=true ∧
    (extended s).Nodup ∧ (extended s).Chain' (fun a b => G a b=true) ∧ (∀v:(Vertex 11),v∈extended s) ∧
    (s.close=[] ∨ ∀two, let ts:=targetSteps s two
      ts.length≤(if two then 10 else 12) ∧
      CubicTrap.HaarPentagon.OriginalContact110.verifies (vtx s.z) (vtx s.q) (splitOrder s) ts=true ∧
      bothIn (ts.foldl step (splitOrder s)) (facing two)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> revert k <;> decide +kernel

/-- If the committed cross-arm turn does not immediately allow extension,
either hole-facing block can be prescribed as a meeting place. The first
contact is kept in the same bounded path of rotations. -/
theorem every_contact {U W : List (Vertex 11)} (pu : U.Perm L) (pr : W.Perm R)
    (hu : U.head?=some (vtx 75)) (hr : W.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lr : EdgeChain fourEdge W)
    {left : Bool} {q : (Vertex 11)} (hit : touch U W left q) :
    let P:=assemble U W; let S:=commit P left q
    ∃z, (tipArm U W left).getLast?=some z ∧ EndTurn G P S ∧ preserve z q S ∧
      (∃n≤5, ∃T, LockedSteps z q n S T ∧ ∃H, (H=h::T ∨ H=h::T.reverse) ∧
        H.Nodup ∧ EdgeChain G H ∧ ∀v:(Vertex 11),v∈H) ∧
      ((∃H, (H=h::S ∨ H=h::S.reverse) ∧ H.Nodup ∧ EdgeChain G H ∧ ∀v:(Vertex 11),v∈H) ∨
        ∀two, ∃n≤(if two then 10 else 12), ∃T, LockedSteps z q n S T ∧ bothIn T (facing two)) := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩:=six_orders pu pr hu hr lu lr
  obtain ⟨k,hi,hj,hl,hq⟩:=which hit
  cases hi; cases hj; cases hl; cases hq
  let s:=plan k
  obtain ⟨tip,mv,hold,bnd,ok,nd,lg,span,alts⟩:=valid k
  have direction : extended s=h::result s ∨ extended s=h::(result s).reverse := by
    cases he:s.flip <;> simp [extended,he]
  refine ⟨_,tip,(CubicTrap.HaarPentagon.OriginalContact110.one mv).1,hold,⟨_,bnd,_,
    CubicTrap.HaarPentagon.OriginalContact110.replay _ _ _ _ ok,_,direction,nd,lg,span⟩,?_⟩
  rcases alts with stop|both
  · apply Or.inl
    have eqv : result s=splitOrder s := by change s.close.foldl step _=_; rw [stop]; rfl
    refine ⟨extended s,?_,nd,lg,span⟩
    change extended s=h::splitOrder s ∨ extended s=h::(splitOrder s).reverse
    simpa only [eqv] using direction
  · right
    intro two
    obtain ⟨le,checked,last⟩:=both two
    exact ⟨_,le,_,CubicTrap.HaarPentagon.OriginalContact110.replay _ _ _ _ checked,last⟩

end CubicTrap.HaarPentagon.UnicyclicContact110
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.six_orders
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.every_contact
