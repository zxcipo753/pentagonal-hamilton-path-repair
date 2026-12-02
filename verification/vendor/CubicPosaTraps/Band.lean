import Graph

namespace CubicTrap

def height (x : V 0) : ℤ := x.1

theorem reduce_flip (m) (x : V 0) : reduce m (flip x) = flip (reduce m x) := rfl
theorem reduce_up (m) (x : V 0) : reduce m (up x) = up (reduce m x) := by
  apply Prod.ext
  case snd => rfl
  change ((height x+1 : ℤ) : ZMod m) = ((height x) : ZMod m)+1
  push_cast
  rfl
theorem reduce_down (m) (x : V 0) : reduce m (down x) = down (reduce m x) := by
  apply Prod.ext
  case snd => rfl
  change ((height x-1 : ℤ) : ZMod m) = ((height x) : ZMod m)-1
  push_cast
  rfl
theorem reduce_mirror (m) (x : V 0) : reduce m (mirror x) = mirror (reduce m x) := by
  apply Prod.ext
  case snd => rfl
  change ((-1-height x : ℤ) : ZMod m) = -1-((height x) : ZMod m)
  push_cast
  rfl

theorem reduce_adj (m) {x y : V 0} (h : adj x y = true) :
    adj (reduce m x) (reduce m y) = true := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl (reduce_flip ..))
  · exact adj_iff.mpr (.inr (.inl (reduce_up ..)))
  · exact adj_iff.mpr (.inr (.inr (reduce_down ..)))

theorem local_onto (m) (x : V 0) (z : V m) (h : adj (reduce m x) z = true) :
    ∃ y, adj x y = true ∧ reduce m y = z := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact ⟨flip x,adj_iff.mpr (.inl rfl),reduce_flip ..⟩
  · exact ⟨up x,adj_iff.mpr (.inr (.inl rfl)),reduce_up ..⟩
  · exact ⟨down x,adj_iff.mpr (.inr (.inr rfl)),reduce_down ..⟩

theorem band_inj {m : ℕ} (lo : ℤ) {x y : V 0}
    (hx : lo ≤ (height x) ∧ (height x) < lo + m)
    (hy : lo ≤ (height y) ∧ (height y) < lo + m)
    (he : reduce m x = reduce m y) : x = y := by
  apply Prod.ext
  case snd => exact congrArg (fun v : V m => v.2) he
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg (fun v : V m => v.1) he)
  change (height x) ≡ (height y) [ZMOD ↑m] at h
  have hh := h.sub_right lo
  change ((height x)-lo)%m = ((height y)-lo)%m at hh
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hh
  change (height x) = (height y)
  omega

def InRoom (x : V 0) : Prop := 0 ≤ (height x) ∧ (height x) ≤ 9

theorem room_adj_eq {m : ℕ} (hm : 20 ≤ m) {x y : V 0} (hx : InRoom x) (hy : InRoom y) :
    adj x y = adj (reduce m x) (reduce m y) := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨reduce_adj m, fun h => ?_⟩
  obtain ⟨z,hz,hred⟩ := local_onto m x _ h
  have bounds : -1 ≤ (height z) ∧ (height z) ≤ 10 := by
    unfold InRoom at hx
    rcases adj_iff.mp hz with rfl|rfl|rfl
    · change -1 ≤ height x ∧ height x ≤ 10; omega
    · change -1 ≤ height x + 1 ∧ height x + 1 ≤ 10; omega
    · change -1 ≤ height x - 1 ∧ height x - 1 ≤ 10; omega
  have hzy : z = y := band_inj (-1) (by omega) (by unfold InRoom at hy; omega) hred
  exact hzy ▸ hz

theorem opposite_bands {m : ℕ} (hm : 20 ≤ m) {x y : V 0} (hx : InRoom x) (hy : InRoom y) :
    reduce m x ≠ mirror (reduce m y) := by
  rw [← reduce_mirror]
  intro h
  unfold InRoom at hx hy
  have eq := band_inj (-10) (by omega : -10 ≤ (height x) ∧ (height x) < -10 + m)
      (by change -10 ≤ -1-(height y) ∧ -1-(height y) < -10 + m; omega) h
  have := congrArg (fun v : V 0 => (height v)) eq
  change (height x) = -1-(height y) at this
  omega

end CubicTrap
