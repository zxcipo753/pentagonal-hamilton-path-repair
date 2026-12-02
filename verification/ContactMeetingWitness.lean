import FirstContactMeeting
import OriginalContactOrders

namespace CubicTrap.HaarPentagon.OriginalContact110

open Posa PosaExchange Alternating SharpRepair PentagonFactor PentagonFactor.ContactMeeting
open WrongWay110 Transfer110 RootMoves PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal

private abbrev K := withoutEdge G f (mate param f)
private abbrev receiver := recipientRow.map vtx
private abbrev targetBlock : Block 11 := (true,1)
set_option maxRecDepth 48000
set_option maxHeartbeats 26000000

/-- Three additional protected orientations reached after a fifth colour
is introduced. The original fifteen rows need not stay four-coloured. -/
private def extraRows : Fin 3 → List Nat := ![[75, 79, 78, 33, 34, 30, 31, 32, 57, 58, 59, 55, 56, 36, 37, 62, 63, 64, 60, 0, 4, 3, 2, 82, 81, 80, 84, 83, 38, 39, 35, 95, 96, 21, 20, 24, 23, 22, 102, 103, 104, 100, 101, 26, 25, 29, 99, 98, 97, 17, 18, 19, 15, 16, 91, 90, 94, 93, 92, 12, 13, 14, 10, 11, 86, 85, 89, 88, 87, 7, 6, 5, 9, 8, 108, 109, 105, 106, 107, 27, 28],
  [75, 79, 78, 33, 32, 57, 58, 59, 55, 56, 36, 35, 39, 38, 37, 62, 63, 64, 60, 0, 4, 3, 2, 82, 83, 84, 80, 81, 6, 5, 9, 8, 7, 87, 88, 89, 85, 86, 11, 10, 14, 13, 12, 92, 93, 94, 90, 91, 16, 15, 19, 18, 17, 97, 98, 99, 95, 96, 21, 20, 24, 23, 22, 102, 103, 104, 34, 30, 31, 106, 105, 109, 108, 107, 27, 28, 29, 25, 26, 101, 100],
  [75, 79, 78, 33, 34, 30, 90, 91, 16, 15, 19, 18, 17, 97, 98, 99, 95, 96, 21, 20, 24, 94, 93, 92, 12, 13, 14, 10, 11, 86, 85, 89, 88, 87, 7, 8, 9, 5, 6, 81, 80, 84, 83, 82, 2, 3, 4, 0, 60, 64, 63, 62, 37, 38, 39, 35, 36, 56, 55, 59, 58, 57, 32, 31, 106, 105, 109, 108, 107, 27, 28, 29, 25, 26, 101, 100, 104, 103, 102, 22, 23]]
private def orientation (i : Fin 18) : List V :=
  if h : i.val<15 then (donorRows ⟨i.val,h⟩).map vtx
  else (extraRows ⟨i.val-15,by omega⟩).map vtx

private def neighbours : Fin 18 → List (Fin 18) := ![[0, 9], [1, 10, 16], [2, 3, 4], [2, 3, 10], [2, 4, 5], [4, 5], [6, 7, 15], [6, 7, 8], [7, 8, 9], [0, 8, 9], [1, 3, 10], [11, 12, 17], [11, 12, 13], [12, 13, 14], [13, 14], [6, 15], [1, 16], [11, 17]]

private theorem step_table (i : Fin 18) {Q : List V} (mv : Q∈rightMoves K (orientation i)) :
    ∃j∈neighbours i, orientation j=Q := by
  have tab : ∀i : Fin 18, (rightMoves K (orientation i)).toFinset =
      ((neighbours i).map orientation).toFinset := by decide +kernel
  exact List.mem_map.mp (List.mem_toFinset.mp ((tab i) ▸ List.mem_toFinset.mpr mv))

private theorem donor_invariant (i : Fin 18) {Q : List V} (run : Rooted K (orientation i) Q) :
    ∃j, orientation j=Q := by
  induction run with
  | refl => exact ⟨i,rfl⟩
  | tail _ mv ih =>
    obtain ⟨j,rfl⟩:=ih
    obtain ⟨k,_,eq⟩:=step_table j mv
    exact ⟨k,eq⟩

private theorem recipient_invariant {Q : List V} (run : Rooted K receiver Q) : Q=receiver := by
  have checked : (rightMoves K receiver).toFinset={receiver} := by decide +kernel
  induction run with
  | refl => rfl
  | tail _ mv ih => subst_vars; exact Finset.mem_singleton.mp (checked ▸ List.mem_toFinset.mpr mv)

private def observes (U : List V) (z : V) (b : Block 11) : Prop :=
  z.1=b ∨ ∃x : V, x.1=b ∧ x∉U ∧ K z x=true

private instance (U : List V) (z : V) (b : Block 11) : Decidable (observes U z b) := by
  unfold observes
  infer_instance

private theorem donor_avoids (i : Fin 18) {z : V} (h : (orientation i).getLast?=some z) :
    ¬observes (orientation i) z targetBlock := by
  have tab : ∀i : Fin 18, ((orientation i).getLast?).all
    (fun tip=> !decide (observes (orientation i) tip targetBlock))=true := by decide +kernel
  simpa only [h,Option.all_some,Bool.not_eq_true',decide_eq_false_iff_not] using tab i

private theorem recipient_observes {z : V} {b : Block 11} (h : receiver.getLast?=some z)
    (touch : observes receiver z b) : b=targetBlock := by
  have tip : receiver.getLast?=some (vtx 61) := by decide +kernel
  have eqz:=Option.some.inj (h.symm.trans tip)
  exact (show ∀b : Block 11, observes receiver (vtx 61) b → b=targetBlock by decide +kernel) b (eqz ▸ touch)

private theorem belongsToBlock (C : Rim G (mate param)) (i : Fin 5) :
    (C.f i).1=(C.f 0).1 := by
  exact CubicTrap.PentagonFactor.rim_blocks (frame param) C i

private theorem observed {U : List V} {z : V} (C : Rim G (mate param))
    (hit : (∃i,z=C.f i) ∨ ∃i,C.f i∉U ∧ K z (C.f i)=true) :
    observes U z (C.f 0).1 := by
  rcases hit with ⟨i,rfl⟩|⟨i,missing,edge⟩
  · exact .inl (belongsToBlock C i)
  · exact .inr ⟨C.f i,belongsToBlock C i,missing,edge⟩

/-- For every original four-colour input, the independently rooted arms
cannot even touch a common pentagon. The invariant allows all five matching
colours during the preparation and protects only the specified edge. -/
theorem disjoint_original_touch {U R : List V}
    (pu : U.Perm firstArm) (pr : R.Perm secondArm)
    (hu : U.head?=some (vtx 75)) (hr : R.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lr : EdgeChain G R) (C : Rim G (mate param)) :
    ¬(CanTouch C K U ∧ CanTouch C K R) := by
  obtain ⟨⟨i,form⟩,rfl⟩:=original_orders pu pr hu hr lu lr
  let initial : Fin 18 := ⟨i.val,by omega⟩
  have row : U=orientation initial := by simpa [orientation,initial,i.isLt] using form
  rintro ⟨⟨A,z,run,tip,left⟩,⟨B,w,runR,tipR,right⟩⟩
  obtain rfl:=recipient_invariant runR
  obtain block:=recipient_observes tipR (observed C right)
  obtain ⟨j,state⟩:=donor_invariant initial (row ▸ run)
  have left' := observed C left
  have same : observes A z (C.f 0).1 := by
    rcases left' with h|⟨x,hx,out,live⟩
    · exact .inl h
    · exact .inr ⟨x,hx,fun ha=>out ((reach_perm run.reach).mem_iff.mp ha),live⟩
  exact donor_avoids j (state.symm ▸ tip) (state.symm ▸ (block ▸ same))

end CubicTrap.HaarPentagon.OriginalContact110
#print axioms CubicTrap.HaarPentagon.OriginalContact110.disjoint_original_touch
