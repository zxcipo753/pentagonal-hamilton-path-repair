import TerminalCycle
import PentIsolated

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.can_turn from PentEscape
open private forced_two used_oriented from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- If the tip has reached the punctured pentagon but no final two-edge
repair exists, the prefix on the far side of the forced 4--3 edge is itself
a trapped fixed-root path. The suffix closes up through 2--3. -/
theorem punctured_prefix_trap (g : Frame α ι e) (B : Rim e g.mate) {p : List α}
    (nd : p.Nodup) (legal : p.Chain' (fun x y => e x y=true))
    (support : ∀ v, v∈p ↔ v≠B.f 0) (last : p.getLast?=some (B.f 2))
    (fail : ¬ TerminalRepair e p (B.f 0)) :
    ∃ A C : List α, p=A.reverse++C ∧ A.head?=some (B.f 4) ∧
      C.head?=some (B.f 3) ∧ C.getLast?=some (B.f 2) ∧
      2≤A.length ∧ ¬CanGrowRight e A := by
  have touch : e (B.f 4) (B.f 0)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have near : e (B.f 2) (B.f 3)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have ni : ¬ IsEnd p (B.f 4) := fun tip => fail (.exposed legal tip touch)
  have used := (forced_two (p:=p) (a:=B.f 3) (b:=g.mate (B.f 4)) nd
    ((support _).mpr (fun eqv => (by decide : (4:Fin 5)≠0) (B.f.injective eqv))) ni (by
      intro y uy
      rcases (B.adj 4 _).mp (uses_legal g.symm legal uy) with n|n|n
      · exact .inl n
      · have hy := (support y).mp (uses_mem (uses_symm uy))
        exact (hy n).elim
      · exact .inr n)).1
  rcases used_oriented used with fwd|back
  · obtain ⟨pre,t,hp⟩ := fwd
    let A := (pre++[B.f 4]).reverse
    let C := B.f 3::t
    have same : p=A.reverse++C := by simpa [A,C,List.append_assoc] using hp
    have headA : A.head?=some (B.f 4) := by simp [A]
    have headC : C.head?=some (B.f 3) := rfl
    have lastC : C.getLast?=some (B.f 2) := by
      rw [same,List.getLast?_append_of_ne_nil _ (by simp [C])] at last
      exact last
    have reversed : p.reverse=C.reverse++A := by simp [same,List.reverse_append]
    have sz : 2≤A.length := by
      by_cases z : pre=[]
      · exact (ni (.inl (by simp [hp,z]))).elim
      · have n := List.length_pos_iff.mpr z
        simp [A]; omega
    refine ⟨A,C,same,headA,headC,lastC,sz,?_⟩
    intro grow
    apply fail
    apply TerminalRepair.flip g.symm
    rw [reversed]
    have n := List.nodup_reverse.mpr nd
    have l := List.chain'_reverse.mpr (legal.imp (fun _ _ a => g.symm _ _ a))
    rw [reversed] at n l
    exact terminal_cycle_repair g.symm C A headC lastC headA near touch n l
      (fun v vh => reversed ▸ List.mem_reverse.mpr ((support v).mpr vh)) grow
  · obtain ⟨u,move,tip,_⟩ := CubicTrap.PentEscape.can_turn last near back
    have r : Reach e p u := .right .start move
    exact (fail ⟨u,u,r,.refl _,⟨edges u,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm legal r,B.f 4,.inr tip,touch⟩).elim

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.punctured_prefix_trap
