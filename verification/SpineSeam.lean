import TailBlockTrace
import HaarFamily
import CyclePhysicalTurns

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.PentagonFactor.ShieldPort.seam_neighbour from AdverseTailRank
variable {α ι : Type} {e : α → α → Bool}

/-- Consecutive-block compression preserves the last physical block. -/
theorem blockTrace_last (g : Frame α ι e) [DecidableEq ι] (L : List α) :
    (blockTrace g L).getLast? = L.getLast?.map g.block := by
  have go (tail : List α) (x : α) : (g.block x::changes g x tail).getLast? =
      (x::tail).getLast?.map g.block := by
    induction tail generalizing x with
    | nil => rfl
    | cons y ys ih =>
      change (g.block x :: (if g.block x=g.block y then _ else _)).getLast?=_
      split
      · rename_i eqb
        rw [eqb]
        exact ih y
      · exact ih y
  cases L with
  | nil => rfl
  | cons x t => exact go t x

/-- A rooted rotation cannot change the first matching seam in the strict
tail. Both excluded rim neighbours have already appeared in the fixed prefix. -/
theorem rooted_trace_seam (g : Frame α ι e) [DecidableEq ι] (D : Rim e g.mate)
    (K R L : List α) (head : K.head?=some (D.f 0)) (nz : R≠[])
    (nd : (K++D.f 2::D.f 3::D.f 4::R).Nodup)
    (law : EdgeChain e (K++D.f 2::D.f 3::D.f 4::R))
    (run : Rooted e (D.f 4::R) (D.f 4::L)) {z : α}
    (last : (D.f 4::L).getLast?=some z) :
    L.head?=some (g.mate (D.f 4)) ∧
    (blockTrace g L).head?=some (g.block (g.mate (D.f 4))) ∧
    (blockTrace g L).getLast?=some (g.block z) := by
  have full := (rooted_prefix (K++[D.f 2,D.f 3]) run).reach
  have nl : L≠[] := by
    have pm := (reach_perm run.reach).cons_inv
    intro eqn
    subst L
    exact nz (List.length_eq_zero_iff.mp pm.length_eq.symm)
  cases L with
  | nil => contradiction
  | cons x xs =>
    have nd' : (K++D.f 2::D.f 3::D.f 4::x::xs).Nodup := by
      simpa using (reach_perm full).nodup_iff.mpr (by simpa using nd)
    have law' : EdgeChain e (K++D.f 2::D.f 3::D.f 4::x::xs) := by
      simpa using reach_path g.symm (by simpa using law) full
    have seam := CubicTrap.PentagonFactor.ShieldPort.seam_neighbour D head nd' law'
    have tip : (x::xs).getLast?=some z := last
    exact ⟨by simp [seam],by simp [blockTrace,seam],by rw [blockTrace_last,tip];rfl⟩

end CubicTrap.PentagonFactor.ShieldPort

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves PentagonFactor
open PentagonFactor.ShieldPort
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {p : Nat}

/-- The two ends of the quotient spine lie on the same Haar shore. Its
first block and the shield are both matching neighbours of the seam rim. -/
theorem strict_trace_same_shore (r : ZMod p) (H D : Rim (adj r) (mate r))
    {i : Fin 5} (outer : mate r (H.f i)=D.f 2) (K R L : List (Vertex p))
    (head : K.head?=some (D.f 0)) (nz : R≠[])
    (nd : (K++D.f 2::D.f 3::D.f 4::R).Nodup)
    (law : EdgeChain (adj r) (K++D.f 2::D.f 3::D.f 4::R))
    (run : Rooted (adj r) (D.f 4::R) (D.f 4::L)) {z : Vertex p}
    (last : (D.f 4::L).getLast?=some z) (atF : (frame r).block z=(frame r).block (H.f i)) :
    let q := blockTrace (frame r) L
    q.head?=some ((frame r).block (mate r (D.f 4))) ∧
    q.getLast?=some ((frame r).block (H.f i)) ∧
    ((frame r).block (mate r (D.f 4))).1=((frame r).block (H.f i)).1 := by
  obtain ⟨_,hd,tl⟩ := rooted_trace_seam (frame r) D K R L head nz nd law run last
  refine ⟨hd,tl.trans (congrArg some atF),?_⟩
  have same := (CubicTrap.PentagonFactor.rim_blocks (frame r) D 4).trans
    (CubicTrap.PentagonFactor.rim_blocks (frame r) D 2).symm
  calc
    ((frame r).block (mate r (D.f 4))).1 = !((frame r).block (D.f 4)).1 := rfl
    _ = !((frame r).block (D.f 2)).1 := congrArg (fun (b : Block p)=> !b.1) same
    _ = !((frame r).block (mate r (H.f i))).1 := by rw [outer]
    _ = ((frame r).block (H.f i)).1 := by change (!(!((H.f i).1.1)))=(H.f i).1.1; simp

end CubicTrap.HaarPentagon
#print axioms CubicTrap.PentagonFactor.ShieldPort.rooted_trace_seam
#print axioms CubicTrap.HaarPentagon.strict_trace_same_shore
