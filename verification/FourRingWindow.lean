import HexagonExterior

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

private theorem four_mask : ∀ m : Fin 4 → Bool,
    (∀ j : Fin 3, m j.castSucc → ¬ m j.succ) →
    (∀ j : Fin 2, m j.castSucc.castSucc → ¬ m j.succ.succ) →
    (m 0 → ¬ m 3) → (Finset.univ.filter (fun j => m j)).card ≤ 1 := by decide

/-- A four-site path with no internal hexagon edges and no pair of marked endpoints
contains at most one site of the hexagon. -/
theorem four_ring_window {ι : Type} (G : SimpleGraph ι) (floor : 6 ≤ G.girth)
    (b : Fin 6 → ι) (binj : Function.Injective b) (ring : ∀ j, G.Adj (b j) (b (j+1)))
    (w : Fin 4 → ι) (winj : Function.Injective w)
    (arc : ∀ j : Fin 3, G.Adj (w j.castSucc) (w j.succ))
    (off : ∀ (j : Fin 3) (i k : Fin 6), w j.castSucc = b i → w j.succ = b k → False)
    (noThree : ¬ (w 0 ∈ Set.range b ∧ w 3 ∈ Set.range b)) :
    (Finset.univ.filter (fun j : Fin 4 => w j ∈ Set.range b)).card ≤ 1 := by
  classical
  let M (j : Fin 4) : Prop := w j ∈ Set.range b
  have one (j : Fin 3) : M j.castSucc → ¬ M j.succ := by
    rintro ⟨i,hi⟩ ⟨k,hk⟩
    exact off j i k hi.symm hk.symm
  have two (j : Fin 2) : M j.castSucc.castSucc → ¬ M j.succ.succ := by
    rintro ⟨i,hi⟩ ⟨k,hk⟩
    have mid (u) (hu : b u = w j.castSucc.succ) := off j.castSucc i u hi.symm hu.symm
    have e₁ : G.Adj (b i) (w j.castSucc.succ) := by rw [hi]; exact arc j.castSucc
    have e₂ : G.Adj (b k) (w j.castSucc.succ) := by rw [hk]; exact (arc j.succ).symm
    have ik := hexagon_outside_unique G floor b binj ring _ mid e₁ e₂
    have eqv := congrArg Fin.val (winj (hi.symm.trans ((congrArg b ik).trans hk)))
    change j.val = j.val + 1 + 1 at eqv
    omega
  have three : M 0 → ¬ M 3 := fun hu hv => noThree ⟨hu,hv⟩
  have bound := four_mask (fun j => decide (M j)) (by simpa using one)
    (by simpa using two) (by simpa using three)
  simpa [M] using bound

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.four_ring_window
