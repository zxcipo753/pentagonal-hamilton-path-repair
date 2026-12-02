import ShortRingDetour

namespace CubicTrap.PentagonFactor.CycleFlow
open scoped Classical

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem local_mask : ∀ m : Fin 7 → Bool,
    (∀ j : Fin 6, m j.castSucc → ¬ m j.succ) →
    (∀ j : Fin 5, m j.castSucc.castSucc → ¬ m j.succ.succ) →
    (m 0 → m 3 → ¬ m 6) → (Finset.univ.filter (fun j => m j)).card ≤ 2 := by decide

/-- A simple seven-vertex path using no edges between two hexagon sites
meets the hexagon in at most two vertices. -/
theorem seven_ring_window {ι : Type} (G : SimpleGraph ι) (floor : 6 ≤ G.girth)
    (b : Fin 6 → ι) (binj : Function.Injective b) (ring : ∀ j, G.Adj (b j) (b (j+1)))
    (w : Fin 7 → ι) (winj : Function.Injective w)
    (arc : ∀ j : Fin 6, G.Adj (w j.castSucc) (w j.succ))
    (off : ∀ (j i k : Fin 6), w j.castSucc = b i → w j.succ = b k → False) :
    (Finset.univ.filter (fun j : Fin 7 => w j ∈ Set.range b)).card ≤ 2 := by
  classical
  let M (j : Fin 7) : Prop := w j ∈ Set.range b
  have one (j : Fin 6) : M j.castSucc → ¬ M j.succ := by
    rintro ⟨i,hi⟩ ⟨k,hk⟩
    exact off j i k hi.symm hk.symm
  have two (j : Fin 5) : M j.castSucc.castSucc → ¬ M j.succ.succ := by
    rintro ⟨i,hi⟩ ⟨k,hk⟩
    have mid (u) (hu : b u = w j.castSucc.succ) := off j.castSucc i u hi.symm hu.symm
    have e₁ : G.Adj (b i) (w j.castSucc.succ) := by rw [hi]; exact arc j.castSucc
    have e₂ : G.Adj (b k) (w j.castSucc.succ) := by rw [hk]; exact (arc j.succ).symm
    have ik := hexagon_outside_unique G floor b binj ring _ mid e₁ e₂
    have eqv := congrArg Fin.val (winj (hi.symm.trans ((congrArg b ik).trans hk)))
    change j.val = j.val + 1 + 1 at eqv
    omega
  have antipodes (a x y z : Fin 7) (az : a ≠ z)
      (ax : G.Adj (w a) (w x)) (xy : G.Adj (w x) (w y)) (yz : G.Adj (w y) (w z))
      (xout : ¬ M x) (yout : ¬ M y) (i k : Fin 6) (hi : b i = w a) (hk : b k = w z) :
      k = i + 3 := by
    apply three_edge_antipodes G floor b binj ring (w x) (w y)
      (fun j h => xout ⟨j,h⟩) (fun j h => yout ⟨j,h⟩)
    · exact fun eqv => az (winj (hi.symm.trans ((congrArg b eqv).trans hk)))
    · simpa [hi] using ax
    · exact xy
    · simpa [hk] using yz
  have triple : M 0 → M 3 → ¬ M 6 := by
    intro h0 h3 h6
    obtain ⟨i,hi⟩ := h0
    obtain ⟨j,hj⟩ := h3
    obtain ⟨k,hk⟩ := h6
    have ij := antipodes 0 1 2 3 (by decide) (arc 0) (arc 1) (arc 2)
      (one 0 ⟨i,hi⟩) (fun h => one 2 h ⟨j,hj⟩) i j hi hj
    have jk := antipodes 3 4 5 6 (by decide) (arc 3) (arc 4) (arc 5)
      (one 3 ⟨j,hj⟩) (fun h => one 5 h ⟨k,hk⟩) j k hj hk
    have antipodal_twice : ∀ u : Fin 6, u+3+3 = u := by decide
    have ki : k = i := jk.trans ((congrArg (· + 3) ij).trans (antipodal_twice i))
    exact (by decide : (6 : Fin 7) ≠ 0) (winj (hk.symm.trans ((congrArg b ki).trans hi)))
  have bound := local_mask (fun j => decide (M j)) (by simpa using one)
    (by simpa using two) (by simpa using triple)
  simpa [M] using bound

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.seven_ring_window
