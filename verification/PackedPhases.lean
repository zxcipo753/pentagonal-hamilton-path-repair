import PackedPhaseSearch
import PackedPhysicalGoals

namespace CubicTrap.PackedTurns
open HaarPentagon HaarPentagon.OriginalContact110 HaarPentagon.ElevenAtlas HaarPentagon.ElevenAtlasCoverage
open Posa PosaExchange Alternating SharpRepair PentEscape PentagonFactor RootMoves
open private CubicTrap.PackedTurns.before_byte CubicTrap.PackedTurns.last_byte from PackedPhysicalTurns
open private CubicTrap.HaarPentagon.close_at CubicTrap.HaarPentagon.restore from TerminalPaletteDescent
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation

def repairTest (edge : Nat→Nat→Bool) (near : Nat→Fin 3→Nat) (hole fuel : Nat) (s : Nat×Nat) :=
  oneSwitchTest edge near (goalUsing edge hole) fuel s

private theorem flipped_goal {r : ZMod 11} {edge : Nat→Nat→Bool} {h : Nat} {P : List Nat}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (ne : P≠[]) (small : ∀x∈P,x<110)
    (nd : (P.map vtx).Nodup) (law : EdgeChain (HaarPentagon.adj r) (P.map vtx))
    (span : ∀x,x∈P.map vtx ↔ x≠vtx h) (ok : goalUsing edge h (pair P.reverse)=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (HaarPentagon.graph r) (vtx h) 2 (P.map vtx) := by
  obtain ⟨a,ha⟩ : ∃a,P.head?=some a := Option.isSome_iff_exists.mp (by cases P <;> simp_all)
  obtain ⟨b,hb⟩ : ∃b,P.getLast?=some b := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have smallA := small a (List.mem_of_mem_head? (by simp [ha]))
  have smallB := small b (List.mem_of_getLast? hb)
  have hm : (P.map vtx).head?=some (vtx a) := by simp [ha]
  have lm : (P.map vtx).getLast?=some (vtx b) := by simp [hb]
  simp only [goalUsing,pair,List.reverse_reverse,CubicTrap.PackedTurns.before_byte small ha,
    CubicTrap.PackedTurns.last_byte small hb,Bool.or_eq_true] at ok
  rcases ok with (left|right)|close
  · exact eleven_endpoint_repair r _ nd law span .start (.inr lm) (sound _ _ smallB left)
  · exact eleven_endpoint_repair r _ nd law span .start (.inl hm) (sound _ _ smallA right)
  · exact CubicTrap.HaarPentagon.close_at nd law span hm lm ((frame r).symm _ _ (sound _ _ smallA close))

/-- A successful packed component traversal gives an ordinary physical repair
under the full protocol. The certified traversal changes moving end at most
once before reaching a neighbour or a cycle through the punctured graph. -/
theorem repairTest_sound {r : ZMod 11} {edge : Nat→Nat→Bool} (near : Nat→Fin 3→Nat) {h fuel : Nat} {P : List Nat}
    (sound : ∀x y,x<110 → edge x y=true → HaarPentagon.adj r (vtx x) (vtx y)=true)
    (len : P.length=109) (small : ∀x∈P,x<110) (nd : (P.map vtx).Nodup)
    (law : EdgeChain (HaarPentagon.adj r) (P.map vtx)) (span : ∀x,x∈P.map vtx ↔ x≠vtx h)
    (ok : repairTest edge near h fuel (pair P)=true) :
    HoleSubdivision.HoleGraph.ExchangeRepair (HaarPentagon.graph r) (vtx h) 2 (P.map vtx) := by
  obtain ⟨A,B,ap,bp,T,S,win⟩ := oneSwitchTest_sound sound near (goalUsing edge h) fuel len small ok
  have pre : Reach (HaarPentagon.adj r) (P.map vtx) (B.reverse.map vtx) :=
    tailReach T.reach (by simpa using CubicTrap.PentagonFactor.flip_reach S.reach)
  have pm : B.reverse.Perm P := B.reverse_perm.trans (bp.trans (A.reverse_perm.trans ap))
  have small' (x) (hx : x∈B.reverse) := small x (pm.mem_iff.mp hx)
  have ne : B.reverse≠[] := by intro no; have eqv:=pm.length_eq; rw [no,len] at eqv; contradiction
  have nd' := (pm.map vtx).nodup_iff.mpr nd
  have law' := reach_path (frame r).symm law pre
  have span' (x) := (pm.map vtx).mem_iff (a:=x) |>.trans (span x)
  apply CubicTrap.HaarPentagon.restore pre
  rcases win with f|f
  · exact flipped_goal sound ne small' nd' law' span' (by simpa using f)
  · exact goalUsing_sound sound ne small' nd' law' span' f

end CubicTrap.PackedTurns
#print axioms CubicTrap.PackedTurns.repairTest_sound
