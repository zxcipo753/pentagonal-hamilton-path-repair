import HaarFamily
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace CubicTrap.HaarPentagon
open scoped Nat

theorem exists_rotation_parameter (p : ℕ) [hp : Fact p.Prime] (cong : p ≡ 1 [MOD 5]) :
    ∃ r : ZMod p, orderOf r=5 := by
  have f : 5 ∣ p-1 := (Nat.modEq_iff_dvd' hp.out.pos).mp cong.symm
  have h : 5 ∣ Fintype.card (ZMod p)ˣ := by
    simpa only [ZMod.card_units_eq_totient,Nat.totient_prime hp.out] using f
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 5 h
  exact ⟨u,orderOf_units.trans hu⟩

theorem unbounded_family (N : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ N<p ∧ (p ≡ 1 [MOD 5]) ∧
    ∃ r : ZMod p, orderOf r=5 := by
  obtain ⟨p,pr,large,cong⟩ := Nat.exists_prime_gt_modEq_one N (by decide : 5≠0)
  letI : Fact p.Prime := ⟨pr⟩
  exact ⟨p,pr,large,cong,exists_rotation_parameter p cong⟩
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.unbounded_family
