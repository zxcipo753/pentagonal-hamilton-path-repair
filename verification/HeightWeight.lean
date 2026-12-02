import Hamilton

/-! A signed height function on the bipartite cyclic strip. -/
namespace PosaExchange
open CubicTrap

def tent (m j : ℕ) : ℤ := max 0 (min ((j : ℤ)-19) ((m : ℤ)-j))

theorem tent_nonneg (m j : ℕ) : 0 ≤ tent m j := le_max_left _ _

theorem tent_zero {m j : ℕ} (h : j ≤ 19) : tent m j = 0 := by
  unfold tent
  omega

private theorem tent_up {m : ℕ} (hm : 20 ≤ m) (z : ZMod m) :
    |tent m (z+1).val - tent m z.val| ≤ 1 := by
  letI : NeZero m := ⟨by omega⟩
  have hz := ZMod.val_lt z
  rw [ZMod.val_add,ZMod.val_one'' (n := m) (by omega)]
  by_cases h : z.val+1<m
  · rw [Nat.mod_eq_of_lt h]
    unfold tent
    push_cast
    rw [abs_le]
    omega
  · have h' : z.val+1=m := by omega
    rw [h',Nat.mod_self]
    unfold tent
    rw [abs_le]
    omega

theorem tent_edge {m : ℕ} (hm : 20 ≤ m) {x y : V m} (h : adj x y = true) :
    |tent m x.1.val - tent m y.1.val| ≤ 1 := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · simp [CubicTrap.flip]
  · simpa only [up,abs_sub_comm] using tent_up hm x.1
  · simpa [down] using tent_up hm (x.1-1)

def sign {m : ℕ} (hm : 2 ∣ m) (x : V m) : ℤ :=
  if vertexColor hm x = 0 then 1 else -1

theorem opposite {m : ℕ} (hm : 2 ∣ m) {x y : V m} (h : adj x y = true) :
    sign hm y = -sign hm x := by
  have rule : ∀ a b : ZMod 2, a ≠ b →
      (if b=0 then (1 : ℤ) else -1) = -(if a=0 then (1 : ℤ) else -1) := by decide
  exact rule _ _ (validColor hm h)

def weight {m : ℕ} (hm : 2 ∣ m) (x : V m) : ℤ := sign hm x * tent m x.1.val

theorem weight_edge {m : ℕ} (hm : 20 ≤ m) (even : 2 ∣ m) {x y : V m}
    (h : adj x y = true) : |weight even x + weight even y| ≤ 1 := by
  dsimp only [weight]
  rw [opposite even h]
  have hdiff := tent_edge hm h
  unfold sign
  split
  · simpa [sub_eq_add_neg] using hdiff
  · simpa [sub_eq_add_neg,add_comm] using (abs_sub_comm (tent m x.1.val) (tent m y.1.val) ▸ hdiff :
      |tent m y.1.val - tent m x.1.val| ≤ 1)

theorem deep_neighbour (t : ℕ) {v x : V (12*t+26)} (hv : v.1.val = 6*t+21)
    (h : adj v x = true) : (6*(t:ℤ)+1) ≤ tent (12*t+26) x.1.val := by
  have hd := tent_edge (by omega : 20 ≤ 12*t+26) h
  have ht : tent (12*t+26) v.1.val = 6*(t:ℤ)+2 := by
    rw [hv]; unfold tent; push_cast; omega
  rw [ht,abs_le] at hd
  omega

end PosaExchange
