import FixedSwitch110

namespace CubicTrap.HaarPentagon.FixedSwitch110
open Posa PosaExchange Alternating SharpRepair PentagonFactor
open private CubicTrap.HaarPentagon.FixedSwitch110.noExit CubicTrap.HaarPentagon.FixedSwitch110.noExit_sound from FixedSwitch110

private abbrev V := Vertex 11
private def avoid : Nat→List V→Bool
  | 0,P => CubicTrap.HaarPentagon.FixedSwitch110.noExit P
  | n+1,P => CubicTrap.HaarPentagon.FixedSwitch110.noExit P && (rightMoves (adj (3 : ZMod 11)) P).all (avoid n) &&
      (rightMoves (adj (3 : ZMod 11)) P.reverse).all (fun p=>avoid n p.reverse)

private theorem under {n : Nat} {P Q : List V} (run : Rotations (adj (3 : ZMod 11)) n P Q)
    (fuel : Nat) (good : avoid (n+fuel) P=true) : avoid fuel Q=true := by
  induction run generalizing fuel with
  | start => simpa using good
  | @right n _ _ _ pre mv ih =>
    have old := ih (fuel+1) (by convert good using 2; omega)
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).2 _ mv
  | @left n _ _ _ pre mv ih =>
    have old := ih (fuel+1) (by convert good using 2; omega)
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).2 _ mv

private theorem four_safe : avoid 4 path=true := by decide +kernel

/-- Four unrestricted two-ended turns cannot produce direct exposure or close
the punctured path. The five-turn switched route attains the distance bound. -/
theorem under_five {n : Nat} {Q : List V} (run : Rotations (adj (3 : ZMod 11)) n path Q)
    (budget : n<5) : Stuck Q := by
  have rem := under run (4-n) (by simpa only [show n+(4-n)=4 by omega] using four_safe)
  cases h : 4-n with
  | zero => rw [h] at rem; exact CubicTrap.HaarPentagon.FixedSwitch110.noExit_sound rem
  | succ k => rw [h] at rem; exact CubicTrap.HaarPentagon.FixedSwitch110.noExit_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rem).1).1

end CubicTrap.HaarPentagon.FixedSwitch110
#print axioms CubicTrap.HaarPentagon.FixedSwitch110.under_five
