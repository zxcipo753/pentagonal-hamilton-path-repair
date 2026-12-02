import NearSpanning
import SharpRoom

namespace CubicTrap
open Posa

/-- Use a 59-vertex room at one end and a full 60-vertex room at the other. -/
def sharpSeed (t : ℕ) : List (V 0) :=
  (sharpRoom false).reverse ++ bridge t ++ (sharpRoom true).map (farRoom t)

private theorem left_band {p x} (hp : p ∈ sharpRooms false) (hx : x ∈ p) :
    0 ≤ height x ∧ height x ≤ 9 := sharp_bounds false p hp x hx

theorem sharp_right_band {t : ℕ} {p x} (hp : p ∈ sharpRooms true) (hx : x ∈ p.map (farRoom t)) :
    -6*(t:ℤ)-10 ≤ height x ∧ height x ≤ -6*(t:ℤ)-1 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hh : 0 ≤ height y ∧ height y ≤ 9 := sharp_bounds true p hp y hy
  change -6*(t:ℤ)-10 ≤ -(6*(t:ℤ))+(-1-height y) ∧ -(6*(t:ℤ))+(-1-height y) ≤ -6*(t:ℤ)-1
  omega

theorem sharpSeed_trapped (t : ℕ) : Trapped adj (sharpSeed t) := by
  let f := farRoom t
  let families := (sharpRooms true).map (List.map f)
  have c : ∀ p ∈ families, ∀ q ∈ rightMoves adj p, q ∈ families :=
    transport_closed adj adj f _ (sharp_closed true) (fun _ _ x _ y _ => (far_eq_adj t x y).symm)
  have e : ∀ p ∈ families, Sealed adj p := by
    apply transport_sealed adj adj f _ (sharp_sealed true)
    intro x z h
    refine ⟨f z,?_,far_sq _ _⟩
    have hh := far_eq_adj t x (f z)
    change adj (f x) (farRoom t (farRoom t z)) = adj x (f z) at hh
    rw [far_sq] at hh
    exact hh.symm.trans h
  apply join_trapped adj (sharpRooms false) families (bridge t) (sharp_nonempty false)
    (transport_nonempty f _ (sharp_nonempty true)) (sharp_closed false) c (sharp_sealed false) e
    _ _ _ (sharp_mem false) (List.mem_map_of_mem (f := List.map f) (sharp_mem true))
  · intro p hp q hq x hx hx'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    have := left_band hp hx
    have := sharp_right_band hv hx'
    omega
  · intro x hx p hp hx'
    have := bridge_bounds hx
    have := left_band hp hx'
    omega
  · intro x hx p hp hx'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    have := bridge_bounds hx
    have := sharp_right_band hv hx'
    omega

theorem sharpSeed_nodup (t : ℕ) : (sharpSeed t).Nodup := by
  apply List.nodup_append.mpr
  have inj : Function.Injective (farRoom t) := fun _ _ h =>
    (far_sq _ _).symm.trans ((congrArg (farRoom t) h).trans (far_sq _ _))
  refine ⟨?_,(sharp_nodup true).map inj,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr (sharp_nodup false), bridge_nodup t, ?_⟩
    intro x hx hi
    have := left_band (sharp_mem false) (List.mem_reverse.mp hx)
    have := bridge_bounds hi
    omega
  · intro x h₁ h₂
    have := sharp_right_band (sharp_mem true) h₂
    rcases List.mem_append.mp h₁ with hr|hb
    · have := left_band (sharp_mem false) (List.mem_reverse.mp hr); omega
    · have := bridge_bounds hb; omega

theorem sharpSeed_bounds (t : ℕ) (x : V 0) (h : x ∈ sharpSeed t) :
    -6*(t:ℤ)-10 ≤ height x ∧ height x ≤ 9 := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · have := left_band (sharp_mem false) (List.mem_reverse.mp h); omega
    · have := bridge_bounds h; omega
  · have := sharp_right_band (sharp_mem true) h; omega

theorem sharpStitch_chain (t : ℕ) (p : List (V 0))
    (hpath : p.Chain' (fun x y => adj x y = true)) (hhead : p.head? = some (0,0)) :
    (p.reverse ++ bridge t ++ (sharpRoom true).map (farRoom t)).Chain' (fun x y => adj x y = true) := by
  have hl : p.reverse.Chain' (fun x y => adj x y = true) :=
    List.chain'_reverse.mpr (hpath.imp (fun _ _ h => adj_symm h))
  have hr : ((sharpRoom true).map (farRoom t)).Chain' (fun x y => adj x y = true) :=
    List.chain'_map_of_chain' _ (fun x y (h : adj x y = true) => (far_eq_adj t x y).trans h) (sharp_chain true)
  obtain ⟨a,ha⟩ := List.head?_eq_some_iff.mp hhead
  obtain ⟨b,hb⟩ := List.head?_eq_some_iff.mp (sharp_head true)
  rw [ha,List.reverse_cons] at hl
  rw [hb,List.map_cons] at hr
  have hc : ([(0,0)] ++ bridge t ++ [farRoom t (0,0)]).Chain' (fun x y => adj x y = true) := by
    have he : farRoom t (0,0) = (-6*(t:ℤ)-1,5) := by
      apply Prod.ext
      · change -(6*(t:ℤ))+(-1-0) = -6*(t:ℤ)-1; ring
      · rfl
    rw [he]; exact corridor_chain t
  simpa [ha,hb] using stitch hl hc hr

theorem sharpSeed_chain (t : ℕ) : (sharpSeed t).Chain' (fun x y => adj x y = true) :=
  sharpStitch_chain t _ (sharp_chain false) (sharp_head false)

/-- A path missing a single vertex in a graph of order 36t+120. -/
def sharpWitness (t : ℕ) : List (V (6*t+20)) := (sharpSeed t).map (reduce (6*t+20))

theorem sharpCounterexample (t : ℕ) :
    (sharpWitness t).Nodup ∧ (sharpWitness t).Chain' (fun x y => adj x y = true) ∧
    (sharpWitness t).length = 119+36*t ∧ (sharpWitness t).length+1 = 6*(6*t+20) ∧
    Trapped adj (sharpWitness t) := by
  have inj : ∀ x ∈ sharpSeed t, ∀ y ∈ sharpSeed t, reduce (6*t+20) x = reduce (6*t+20) y → x = y := by
    intro x hx y hy he
    have := sharpSeed_bounds t x hx
    have := sharpSeed_bounds t y hy
    apply band_inj (-6*(t:ℤ)-10) _ _ he <;> push_cast <;> omega
  have hl : (sharpWitness t).length = 119+36*t := by
    simp [sharpWitness,sharpSeed,sharp_length,bridge_length]; omega
  refine ⟨(sharpSeed_nodup t).map_on inj,
    List.chain'_map_of_chain' _ (fun _ _ h => reduce_adj _ h) (sharpSeed_chain t), hl,by rw [hl]; omega, ?_⟩
  exact map_trapped adj adj _ _ (sharpSeed_trapped t) inj (fun _ _ h => reduce_adj _ h) (local_onto _)

end CubicTrap
