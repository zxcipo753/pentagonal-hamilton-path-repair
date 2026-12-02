import HexagonOrbit
import PentShort
import ApproachGeometry

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private simple_route from PentShort
open private protected_right from GuardedProduct
open private CubicTrap.PentagonFactor.PortApproach.prefixedRight from ApproachGeometry
variable {α ι : Type} {e : α → α → Bool}

private theorem cut_schedule [DecidableEq α] {g : Frame α ι e} {f : α} {P Q : List α}
    {L : List (List α)} (steps : List.Chain (fun X Y : List α=>Y∈rightMoves e X ∧ ¬Uses Y f (g.mate f)) P L)
    (distinct : (P::L).Nodup) (last : (P::L).getLast?=some Q) :
    RightRun (withoutEdge e f (g.mate f)) g.mate 0 L.length P Q := by
  induction L generalizing P with
  | nil =>
    obtain rfl := Option.some.inj last
    exact .start (Nat.zero_le _)
  | cons U L ih =>
    obtain ⟨first,rest⟩ := List.chain_cons.mp steps
    have cut := (protected_right first.1 first.2).resolve_left (fun h=>
      (List.nodup_cons.mp distinct).1 (by simp [h]))
    have one : RightRun (withoutEdge e f (g.mate f)) g.mate 0 1 P U :=
      .step (.start (Nat.zero_le _)) cut (Nat.zero_le _)
    simpa only [Nat.add_comm 1,List.length_cons] using one.append
      (ih rest (List.nodup_cons.mp distinct).2 (by simpa using last))

/-- Every specified order in the protected rooted hexagon can be reached
in at most 59 proper right rotations. The schedule lists all intermediate
orders and can be applied to the suffix after any prepared opposite arm. -/
theorem hexagon_short_preparation [DecidableEq α] (g : Frame α ι e) (simple : g.simplePorts)
    {f : α} {P Q : List α} (nz : P≠[]) (nd : P.Nodup) (law : EdgeChain e P)
    (large : 6≤g.quotientGraph.girth) (b : Fin 6 → ι) (onto : ∀v∈shieldBlocks g f P,∃j,b j=v)
    (pair : ∀j,∀v∈shieldBlocks g f P,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1))
    (port : Fin 6 → α) (src : ∀j,g.block (port j)=b j) (dst : ∀j,g.block (g.mate (port j))=b (j+1))
    (run : ShieldRoot g f P Q) :
    ∃L : List (List α),L.length≤59 ∧ (P::L).Nodup ∧ (P::L).getLast?=some Q ∧
      List.Chain (fun X Y : List α=>Y∈rightMoves e X ∧ ¬Uses Y f (g.mate f)) P L ∧
      ∀front : List α,RightRun (withoutEdge e f (g.mate f)) g.mate 0 L.length (front++P) (front++Q) := by
  classical
  obtain ⟨L,steps,distinct,last⟩ := simple_route run
  have member (v) (hv : v∈P::L) : ShieldRoot g f P v := by
    rcases List.mem_cons.mp hv with rfl|inside
    · exact .refl
    · exact steps.induction (ShieldRoot g f P) L (by intro x y step state; exact state.tail step) .refl v inside
  let X := {Q : List α // ShieldRoot g f P Q}
  let perms : X → ↥P.permutations.toFinset := fun q=>⟨q.val,List.mem_toFinset.mpr
    (List.mem_permutations.mpr (reach_perm (ShieldRoot.ordinary q.property).reach))⟩
  letI : Finite X := Finite.of_injective perms (fun _ _ eqv=>Subtype.ext (congrArg (fun q : ↥P.permutations.toFinset=>q.val) eqv))
  let A := (P::L).toFinset
  let incl : A → X := fun q=>⟨q.val,member _ (List.mem_toFinset.mp q.property)⟩
  have n := Nat.card_le_card_of_injective incl (fun _ _ eqv=>Subtype.ext (congrArg (fun q : X=>q.val) eqv))
  have size := hexagon_orbit_at_most_sixty g simple nz nd law large b onto pair port src dst
  have len : Nat.card A=L.length+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup distinct,List.length_cons]
  have bound := (len.symm.trans_le n).trans size
  exact ⟨L,by omega,distinct,last,steps,fun front=>CubicTrap.PentagonFactor.PortApproach.prefixedRight front
    (cut_schedule steps distinct last)⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.hexagon_short_preparation
