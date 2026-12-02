import Band
namespace CubicTrap

def shift (s : ℤ) (x : V 0) : V 0 := (s+height x,x.2)

@[simp] theorem height_shift (s : ℤ) (x : V 0) : height (shift s x) = s+height x := rfl
@[simp] theorem shift_inv (s : ℤ) (x : V 0) : shift (-s) (shift s x) = x := by
  apply Prod.ext
  · change -s+(s+height x)=height x; abel
  · rfl

theorem shift_hom (s : ℤ) {x y : V 0} (he : adj x y = true) :
    adj (shift s x) (shift s y) = true := by
  rcases adj_iff.mp he with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl rfl)
  · apply adj_iff.mpr; right; left
    apply Prod.ext
    · change s+(height x+1)=(s+height x)+1; abel
    · rfl
  · apply adj_iff.mpr; right; right
    apply Prod.ext
    · change s+(height x-1)=(s+height x)-1; abel
    · rfl

theorem shift_adj (s : ℤ) (x y : V 0) : adj (shift s x) (shift s y) = adj x y := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa using shift_hom (-s) h,shift_hom s⟩

end CubicTrap
