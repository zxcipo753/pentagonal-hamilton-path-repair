import NearSpanning

/-! The middle of the path has two complete six-level corridors on either
side of a six-level block missing one vertex. -/

namespace CubicTrap.TwoExchange

/-- Reverse height about the midpoint of the punctured block and multiply
the permutation on the right by the transposition a. -/
def twist (t : ℕ) (x : V 0) : V 0 := ((show ℤ from -12*(t:ℤ)-7-height x),A x.2)

@[simp] theorem height_twist (t : ℕ) (x : V 0) :
    height (twist t x) = -12*(t:ℤ)-7-height x := rfl

theorem twist_sq (t : ℕ) (x : V 0) : twist t (twist t x) = x := by
  apply Prod.ext
  · change -12*(t:ℤ)-7-(-12*(t:ℤ)-7-height x) = height x; omega
  · exact labels.1 x.2

theorem twist_inj (t : ℕ) : Function.Injective (twist t) :=
  fun x y h => (twist_sq t x).symm.trans ((congrArg (twist t) h).trans (twist_sq t y))

theorem twist_surj (t : ℕ) : Function.Surjective (twist t) := fun x => ⟨_,twist_sq t x⟩

private theorem twist_hom (t : ℕ) {x y : V 0} (he : adj x y = true) :
    adj (twist t x) (twist t y) = true := by
  rcases adj_iff.mp he with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl rfl)
  · apply adj_iff.mpr; right; right
    apply Prod.ext
    · change -12*(t:ℤ)-7-(height x+1) = -12*(t:ℤ)-7-height x-1; omega
    · exact (show ∀ i, A (B i) = C (A i) by decide) _
  · apply adj_iff.mpr; right; left
    apply Prod.ext
    · change -12*(t:ℤ)-7-(height x-1) = -12*(t:ℤ)-7-height x+1; omega
    · exact (show ∀ i, A (C i) = B (A i) by decide) _

theorem twist_adj (t : ℕ) (x y : V 0) : adj (twist t x) (twist t y) = adj x y := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [twist_sq] using twist_hom t h, twist_hom t⟩

private def coreInterior : List (V 0) :=
  [(-1,3),(-2,1),(-2,0),(-1,2),(-1,4),(-2,3),(-2,5),(-1,0),(-1,1),(-2,4),(-2,2),
   (-3,0),(-3,1),(-4,4),(-4,2),(-3,5),(-3,3),(-4,1),(-4,0),(-3,2),(-3,4),(-4,3),(-4,5),
   (-5,2),(-6,0),(-6,1),(-5,3),(-5,5),(-6,2),(-6,4),(-5,1),(-5,0),(-6,5)]

private def core : List (V 0) := [(-1,5)] ++ coreInterior ++ [(-6,3)]

private theorem core_chain : core.Chain' (fun x y => adj x y = true) := by decide
private theorem core_nodup : core.Nodup := by decide
private theorem core_bounds : ∀ x ∈ core, -6 ≤ height x ∧ height x ≤ -1 := by decide
private theorem core_gap : ((-5,4) : V 0) ∉ core := by decide

private def place (t : ℕ) := shift (-6*(t:ℤ))
private def placed (t : ℕ) := core.map (place t)
private def back (t : ℕ) := ((bridge t).map (twist t)).reverse

/-- In path order, from the unreflected room to the reflected room. -/
def middle (t : ℕ) : List (V 0) := bridge t ++ placed t ++ back t

private theorem placed_bounds {t : ℕ} {x : V 0} (h : x ∈ placed t) :
    -6*(t:ℤ)-6 ≤ height x ∧ height x ≤ -6*(t:ℤ)-1 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have := core_bounds y hy
  change -6*(t:ℤ)-6 ≤ -6*(t:ℤ)+height y ∧ -6*(t:ℤ)+height y ≤ -6*(t:ℤ)-1
  omega

private theorem back_bounds {t : ℕ} {x : V 0} (h : x ∈ back t) :
    -12*(t:ℤ)-6 ≤ height x ∧ height x ≤ -6*(t:ℤ)-7 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  have := bridge_bounds hy
  simp only [height_twist]
  omega

theorem middle_bounds {t : ℕ} {x : V 0} (h : x ∈ middle t) :
    -12*(t:ℤ)-6 ≤ height x ∧ height x ≤ -1 := by
  rcases List.mem_append.mp h with hh|hh
  · rcases List.mem_append.mp hh with h₁|h₂
    · have := bridge_bounds h₁; omega
    · have := placed_bounds h₂; omega
  · have := back_bounds hh; omega

theorem middle_length (t : ℕ) : (middle t).length = 72*t+35 := by
  have h : core.length = 35 := rfl
  simp only [middle,placed,back,List.length_append,List.length_reverse,List.length_map,bridge_length,h]
  omega

theorem middle_nodup (t : ℕ) : (middle t).Nodup := by
  have inj : Function.Injective (place t) := fun x y h =>
    (shift_inv _ x).symm.trans ((congrArg (shift (-(-6*(t:ℤ)))) h).trans (shift_inv _ y))
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨bridge_nodup _, core_nodup.map inj,?_⟩,
    List.nodup_reverse.mpr ((bridge_nodup _).map (twist_inj _)),?_⟩
  · intro x hx hy
    have := bridge_bounds hx; have := placed_bounds hy; omega
  · intro x hx hy
    have := back_bounds hy
    rcases List.mem_append.mp hx with h|h
    · have := bridge_bounds h; omega
    · have := placed_bounds h; omega

theorem middle_missing (t : ℕ) : (((show ℤ from -6*(t:ℤ)-5),4) : V 0) ∉ middle t := by
  intro h
  have hgt : height (((show ℤ from -6*(t:ℤ)-5),4) : V 0) = -6*(t:ℤ)-5 := rfl
  rcases List.mem_append.mp h with hh|hh
  · rcases List.mem_append.mp hh with h₁|h₂
    · have := bridge_bounds h₁; omega
    · obtain ⟨y,hy,he⟩ := List.mem_map.mp h₂
      have hh := congrArg height he
      change -6*(t:ℤ)+height y = -6*(t:ℤ)-5 at hh
      have hi := congrArg (fun z : V 0 => z.2) he
      have ey : y = ((-5,4) : V 0) := Prod.ext (by change height y = -5; omega) hi
      exact core_gap (ey ▸ hy)
  · have := back_bounds hh; omega

theorem middle_chain (t : ℕ) :
    ([(0,0)] ++ middle t ++ [twist t (0,0)]).Chain' (fun x y => adj x y = true) := by
  let start : V 0 := ((show ℤ from -6*(t:ℤ)-1),5)
  have he : place t (-1,5) = start := by
    apply Prod.ext
    · change -6*(t:ℤ)+(-1) = -6*(t:ℤ)-1; omega
    · rfl
  have hf : place t (-6,3) = twist t start := by
    apply Prod.ext
    · change -6*(t:ℤ)+(-6) = -12*(t:ℤ)-7-(-6*(t:ℤ)-1); omega
    · rfl
  have h₁ := corridor_chain t
  rw [corridor_eq] at h₁
  change ([(0,0)] ++ bridge t ++ [start]).Chain' _ at h₁
  have h₂ : (core.map (place t)).Chain' (fun x y => adj x y = true) := List.chain'_map_of_chain' (place t) (fun _ _ h => shift_hom _ h) core_chain
  simp only [core,List.map_append,List.map_cons,List.map_nil,he,hf] at h₂
  have h₃ : (([(0,0)] ++ bridge t ++ [start]).map (twist t)).Chain' (fun x y => adj x y = true) := List.chain'_map_of_chain' (twist t) (fun _ _ h => twist_hom t h) h₁
  have h₄ := List.chain'_reverse.mpr (h₃.imp (fun _ _ h => adj_symm h))
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at h₄
  have h := stitch h₁ h₂ h₄
  simpa [middle,placed,core,back,List.map_append,he,hf,List.append_assoc] using h

end CubicTrap.TwoExchange
