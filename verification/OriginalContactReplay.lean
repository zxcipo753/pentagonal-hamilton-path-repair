import OriginalContactData
import ProtectedDrop
namespace CubicTrap.HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open WrongWay110 (h f)
open private CubicTrap.HaarPentagon.Saturated110.step from Saturated110
abbrev step := CubicTrap.HaarPentagon.Saturated110.step
def donor (i : Fin 15) := (donorRows i).map vtx
def recipient := recipientRow.map vtx
def assemble (U W : List V) := U.reverse++vtx 76::W
def tipArm (U W : List V) (left : Bool) := if left then U else W
def touch (U W : List V) (left : Bool) (q : V) : Prop :=
  q∈tipArm W U left ∧ ∃z∈(tipArm U W left).getLast?, G z q=true
def commit (P : List V) (left : Bool) (q : V) :=
  step P (left, P.idxOf q + (if left then 0 else 1))
private def ct (r : Route) := commit (assemble (donor r.donor) recipient) r.left (vtx r.pivot)
private def endV (r : Route) := ((tipArm (donor r.donor) recipient r.left).getLast?).getD h
def preserve (z q : V) (P : List V) : Prop := s(z,q)∈edges P ∧ s(f,mate param f)∉edges P
instance (z q : V) (P : List V) : Decidable (preserve z q P) := by unfold preserve; infer_instance
private def moveOK (P Q : List V) (left : Bool) :=
  if left then (rightMoves G P.reverse).contains Q.reverse else (rightMoves G P).contains Q
private def verifies (z q : V) (P : List V) : List (Bool × Nat) → Bool
  | [] => true
  | t::ts => let Q:=step P t
             moveOK P Q t.1 && decide (preserve z q Q) && verifies z q Q ts
private theorem one {l : Bool} {P Q : List V} (ok : moveOK P Q l=true) :
    EndTurn G P Q ∧ Rotations G 1 P Q := by
  cases l with
  | false =>
    have mv : Q∈rightMoves G P := by simpa [moveOK] using ok
    exact ⟨.inl mv,.right .start mv⟩
  | true =>
    have mv : Q.reverse∈rightMoves G P.reverse := by simpa [moveOK] using ok
    exact ⟨.inr mv,by simpa using Rotations.left (Rotations.start (p:=P)) mv⟩

/-- One physical trace records both the count and both edge requirements. -/
inductive LockedSteps (z q : V) : Nat → List V → List V → Prop where
  | done (P) : LockedSteps z q 0 P P
  | next {P S T n} : EndTurn G P S → preserve z q S → LockedSteps z q n S T →
      LockedSteps z q (n+1) P T

theorem LockedSteps.guarded {z q : V} {P Q : List V} {n : Nat} (r : LockedSteps z q n P Q) :
    GuardedTurns G (preserve z q) P Q := by
  induction r with
  | done => exact .refl
  | next t keep _ tail => exact (Relation.ReflTransGen.single ⟨t,keep⟩).trans tail

private theorem replay (z q : V) (P : List V) (ts : List (Bool × Nat))
    (ok : verifies z q P ts=true) : LockedSteps z q ts.length P (ts.foldl step P) := by
  induction ts generalizing P with
  | nil => exact .done _
  | cons t ts ih =>
    simp only [verifies,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .next (one ok.1.1).1 ok.1.2 (ih _ ok.2)

private def lastOrder (r : Route) := r.post.foldl step (ct r)
private def complete (r : Route) :=
  h::(if r.reverseFinal then (lastOrder r).reverse else lastOrder r)
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
private theorem checks (i : Fin 32) : let r:=route i
    (tipArm (donor r.donor) recipient r.left).getLast?=some (endV r) ∧
    moveOK (assemble (donor r.donor) recipient) (ct r) r.left=true ∧
    preserve (endV r) (vtx r.pivot) (ct r) ∧
    verifies (endV r) (vtx r.pivot) (ct r) r.post=true ∧ r.post.length≤7 ∧
    (complete r).Nodup ∧ (complete r).Chain' (fun a b => G a b=true) ∧
    ∀v:V,v∈complete r := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> revert i <;> decide +kernel

private def entriesFor (i : Fin 15) (left : Bool) : List V :=
  ((List.finRange 32).filter (fun j => (route j).donor==i && (route j).left==left)).map
    (fun j => vtx (route j).pivot)

private theorem coverage (i : Fin 15) (left : Bool) :
    ((tipArm recipient (donor i) left).filter
    (fun q => (tipArm (donor i) recipient left).getLast?.any (fun z => G z q))).Perm
      (entriesFor i left) := by revert i left; decide +kernel

theorem lookup {i : Fin 15} {left : Bool} {q : V} (hit : touch (donor i) recipient left q) :
    ∃j, (route j).donor=i ∧ (route j).left=left ∧ vtx (route j).pivot=q := by
  obtain ⟨own,z,last,ed⟩:=hit
  have cand : q∈(tipArm recipient (donor i) left).filter
      (fun q => (tipArm (donor i) recipient left).getLast?.any (fun z => G z q)) :=
    List.mem_filter.mpr ⟨own,by simp [show (tipArm (donor i) recipient left).getLast?=some z from last,ed]⟩
  obtain ⟨j,hj,lab⟩:=List.mem_map.mp ((coverage i left).mem_iff.mp cand)
  have both:=List.mem_filter.mp hj
  have keys:=both.2
  simp only [Bool.and_eq_true,beq_iff_eq] at keys
  exact ⟨j,keys.1,keys.2,lab⟩

def LockedRepair (U W : List V) (left : Bool) (q : V) : Prop :=
  let P:=assemble U W
  let S:=commit P left q
  ∃z, (tipArm U W left).getLast?=some z ∧ EndTurn G P S ∧ preserve z q S ∧
    ∃n≤7, ∃T, LockedSteps z q n S T ∧
      ∃H, (H=h::T ∨ H=h::T.reverse) ∧ H.Nodup ∧ EdgeChain G H ∧ ∀v:V,v∈H

/-- Every listed receipt is a genuine first turn at the selected pivot.
The same contact edge remains present through the final Hamiltonian extension. -/
theorem replay_contact (i : Fin 32) :
    let r:=route i; LockedRepair (donor r.donor) recipient r.left (vtx r.pivot) := by
  let r:=route i
  obtain ⟨last,start,kept,ok,bnd,nd,leg,full⟩:=checks i
  have trace:=replay (endV r) (vtx r.pivot) (ct r) r.post ok
  refine ⟨endV r,last,(one start).1,kept,r.post.length,bnd,lastOrder r,trace,complete r,?_,nd,leg,full⟩
  cases hx : r.reverseFinal <;> simp [complete,hx]
end CubicTrap.HaarPentagon.OriginalContact110
#print axioms CubicTrap.HaarPentagon.OriginalContact110.replay_contact
