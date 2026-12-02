import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace CubicTrap.PentagonFactor.ShieldPort

/-- Counting incidences between six marked sites and seven consecutive offsets. -/
theorem seven_window_count {N : ℕ} [NeZero N] (C : Finset (Fin N)) (hC : C.card = 6)
    (hwin : ∀ t : Fin N,
      (Finset.univ.filter (fun j : Fin 7 => t + (j.val : Fin N) ∈ C)).card ≤ 2) : 21 ≤ N := by
  classical
  let mark (x : Fin N) : ℕ := if x ∈ C then 1 else 0
  have htotal : ∑ x, mark x = 6 := by simpa [mark] using hC
  have hshift (j : Fin 7) : ∑ t : Fin N, mark (t + (j.val : Fin N)) = 6 := by
    exact (Equiv.sum_comp (Equiv.addRight (j.val : Fin N)) mark).trans htotal
  have bound (t : Fin N) : ∑ j : Fin 7, mark (t + (j.val : Fin N)) ≤ 2 := by
    simpa [mark] using hwin t
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t)
  rw [Finset.sum_comm] at h
  simp_rw [hshift] at h
  simp at h
  omega

#print axioms seven_window_count
end CubicTrap.PentagonFactor.ShieldPort
