import UnicyclicContactRepair
import UnicyclicContactInputs
import ContactMeetingWitness

namespace CubicTrap.HaarPentagon.UnicyclicContact110

open Posa PosaExchange Alternating SharpRepair PentagonFactor OriginalContact110
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.OriginalContact110.observes
  CubicTrap.HaarPentagon.OriginalContact110.observed from ContactMeetingWitness
private abbrev K := withoutEdge G f (mate param f)
private abbrev W := Vertex 11
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private def leftNbrs : Fin 3 → List (Fin 3) := ![[0,1],[0,1,2],[1,2]]

private theorem kept {ι : Type} (row : ι→List W)
    (step : ∀i Q, Q∈rightMoves K (row i) → ∃j, Q=row j)
    (i : ι) {U : List W} (run : Rooted K (row i) U) : ∃j,U=row j := by
  induction run with
  | refl => exact ⟨i,rfl⟩
  | tail _ mv ih => obtain ⟨j,rfl⟩:=ih; exact step j _ mv

/-- Complete independent rotation orbits after removing only the shield.
A fifth matching colour is permitted by the move relation. -/
theorem exact_arm_orbits (i : Fin 3) (j : Fin 2) (U V : List W) :
    (Rooted K (leftOrder i) U ↔ ∃k,U=leftOrder k) ∧
    (Rooted K (rightOrder j) V ↔ ∃k,V=rightOrder k) := by
  have lc : ∀i, (rightMoves K (leftOrder i)).toFinset=((leftNbrs i).map leftOrder).toFinset := by decide +kernel
  have rc : ∀j, (rightMoves K (rightOrder j)).toFinset=(List.ofFn rightOrder).toFinset := by decide +kernel
  constructor
  · constructor
    · apply kept leftOrder
      intro v P mv
      obtain ⟨k,_,eqv⟩:=List.mem_map.mp (List.mem_toFinset.mp ((lc v) ▸ List.mem_toFinset.mpr mv))
      exact ⟨k,eqv.symm⟩
    · rintro ⟨k,rfl⟩
      have mid : ∀v, leftOrder 1∈rightMoves K (leftOrder v) ∧ leftOrder v∈rightMoves K (leftOrder 1) := by
        decide +kernel
      exact (Relation.ReflTransGen.single (mid i).1).tail (mid k).2
  · constructor
    · apply kept rightOrder
      intro v P mv
      obtain ⟨k,eqv⟩:=List.mem_ofFn.mp (List.mem_toFinset.mp ((rc v) ▸ List.mem_toFinset.mpr mv))
      exact ⟨k,eqv.symm⟩
    · rintro ⟨k,rfl⟩
      exact Relation.ReflTransGen.single ((show ∀j k, rightOrder k∈rightMoves K (rightOrder j) by decide +kernel) j k)

private theorem no_other_exterior (i : Fin 3) (j : Fin 2) (fl : Bool) {z q : W}
    (tip : (tipArm (leftOrder i) (rightOrder j) fl).getLast?=some z)
    (out : q∉tipArm (leftOrder i) (rightOrder j) fl) (live : G z q=true) :
    q∈tipArm (rightOrder j) (leftOrder i) fl := by
  have table : ∀i j fl, (tipArm (leftOrder i) (rightOrder j) fl).getLast?.all
    (fun x=>decide (∀y : W, y∉tipArm (leftOrder i) (rightOrder j) fl →
      G x y=true → y∈tipArm (rightOrder j) (leftOrder i) fl))=true := by decide +kernel
  have entry:=table i j fl
  simp only [tip,Option.all_some,decide_eq_true_eq] at entry
  exact entry q out live

/-- Even an arbitrary number of independent preparatory turns cannot escape
the ten contact cases. Every arm-external neighbour belongs to the opposite
arm. Committing to any such exterior edge still gives a bounded repair. -/
theorem every_reachable_exterior (i : Fin 3) (j : Fin 2) {U V : List W}
    (leftRun : Rooted K (leftOrder i) U) (rightRun : Rooted K (rightOrder j) V)
    {fl : Bool} {z q : W} (tip : (tipArm U V fl).getLast?=some z)
    (out : q∉tipArm U V fl) (live : G z q=true) :
    let P:=assemble U V; let S:=commit P fl q
    q∈tipArm V U fl ∧ EndTurn G P S ∧ preserve z q S ∧
    (∃n≤5, ∃T, LockedSteps z q n S T ∧ ∃H, (H=h::T ∨ H=h::T.reverse) ∧
      H.Nodup ∧ EdgeChain G H ∧ ∀v:W,v∈H) ∧
    ((∃H, (H=h::S ∨ H=h::S.reverse) ∧ H.Nodup ∧ EdgeChain G H ∧ ∀v:W,v∈H) ∨
      ∀two, ∃n≤(if two then 10 else 12), ∃T, LockedSteps z q n S T ∧ bothIn T (facing two)) := by
  obtain ⟨k,rfl⟩:=((exact_arm_orbits i j U V).1).mp leftRun
  obtain ⟨l,rfl⟩:=((exact_arm_orbits i j (leftOrder k) V).2).mp rightRun
  have other:=no_other_exterior k l fl tip out live
  have cu:=physical_catalogue.2.2.1 k
  have cv:=physical_catalogue.2.2.2.1 l
  obtain ⟨w,hw,start,keep,done,opts⟩:=every_contact cu.1 cv.1 cu.2.1 cv.2.1 cu.2.2 cv.2.2
    (show touch (leftOrder k) (rightOrder l) fl q from ⟨other,z,by simp [tip],live⟩)
  obtain rfl:=Option.some.inj (tip.symm.trans hw)
  exact ⟨other,start,keep,done,opts⟩

/-- All blocks visited or contacted from the given rooted support.
The outside vertex is tested against the original support. -/
def armTouches (P : List W) (b : Block 11) : Prop :=
  ∃U z, Rooted K P U ∧ U.getLast?=some z ∧
    CubicTrap.HaarPentagon.OriginalContact110.observes P z b

private def leftBlocks : Finset (Block 11) := {(false,4),(true,2),(true,5)}
private def rightBlocks : Finset (Block 11) := {(false,3),(true,4),(true,8)}

private theorem exactTouches {ι : Type} [Fintype ι] (row : ι→List W) (i : ι)
    (b : Block 11) (orbit : ∀U, Rooted K (row i) U ↔ ∃k,U=row k) :
    armTouches (row i) b ↔ ∃k, (row k).getLast?.any
      (fun z=>decide (CubicTrap.HaarPentagon.OriginalContact110.observes (row i) z b))=true := by
  constructor
  · rintro ⟨U,z,run,tip,obs⟩
    obtain ⟨k,rfl⟩:=(orbit U).mp run
    exact ⟨k,by simp [tip,obs]⟩
  · rintro ⟨k,ok⟩
    cases hh:(row k).getLast? with
    | none => simp [hh] at ok
    | some z => exact ⟨row k,z,(orbit _).mpr ⟨k,rfl⟩,hh,by simpa only [hh,Option.any_some,
        decide_eq_true_eq] using ok⟩

/-- Both contact sets are exact, and they are disjoint even before one
restricts them to the hole-facing pentagons. -/
theorem exact_touch_sets (i : Fin 3) (j : Fin 2) (b : Block 11) :
    (armTouches (leftOrder i) b ↔ b∈leftBlocks) ∧
    (armTouches (rightOrder j) b ↔ b∈rightBlocks) := by
  rw [exactTouches leftOrder i b (fun U=>(exact_arm_orbits i j U (rightOrder j)).1),
    exactTouches rightOrder j b (fun V=>(exact_arm_orbits i j (leftOrder i) V).2)]
  revert i j b
  decide +kernel

theorem no_common_target (i : Fin 3) (j : Fin 2) (C : PentEscape.Rim G (mate param)) :
    ¬(ContactMeeting.CanTouch C K (leftOrder i) ∧ ContactMeeting.CanTouch C K (rightOrder j)) := by
  rintro ⟨⟨U,a,ru,ut,lu⟩,⟨V,b,rv,vt,lv⟩⟩
  have hits:=exact_touch_sets i j (C.f 0).1
  have lh:=hits.1.mp ⟨U,a,ru,ut,CubicTrap.HaarPentagon.OriginalContact110.observed C lu⟩
  have rh:=hits.2.mp ⟨V,b,rv,vt,CubicTrap.HaarPentagon.OriginalContact110.observed C lv⟩
  exact (show ∀b : Block 11, b∈leftBlocks → b∉rightBlocks by decide +kernel) _ lh rh

end CubicTrap.HaarPentagon.UnicyclicContact110

#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.exact_arm_orbits
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.every_reachable_exterior
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.exact_touch_sets
#print axioms CubicTrap.HaarPentagon.UnicyclicContact110.no_common_target
