import Counterexample
import Shift
import Middle
import Descent

namespace CubicTrap
open Posa

/-- Reflect a room into the band directly beyond the corridor. -/
def farRoom (t : ℕ) (x : V 0) : V 0 := shift (-(6*(t:ℤ))) (mirror x)

theorem far_sq (t) (x : V 0) : farRoom t (farRoom t x) = x := by
  apply Prod.ext
  · change -(6*(t:ℤ)) + (-1-(-(6*(t:ℤ)) + (-1-height x))) = height x
    ring
  · exact labels.2.2.2.1 x.2

theorem far_eq_adj (t) (x y : V 0) :
    adj (farRoom t x) (farRoom t y) = adj x y := by rw [farRoom,farRoom,shift_adj,mirror_adj]

private theorem near_bounds {p x} (hp : p ∈ rooms) (hx : x ∈ p) :
    0 ≤ height x ∧ height x ≤ 9 := rooms_bounds _ hp _ hx

private theorem far_bounds {p x} {t : ℕ} (hp : p ∈ rooms) (hx : x ∈ p.map (farRoom t)) :
    -6*(t:ℤ)-10 ≤ height x ∧ height x ≤ -6*(t:ℤ)-1 := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hh := near_bounds hp hy
  change -6*(t:ℤ)-10 ≤ -(6*(t:ℤ))+(-1-height y) ∧ -(6*(t:ℤ))+(-1-height y) ≤ -6*(t:ℤ)-1
  omega

def longSeed (t : ℕ) : List (V 0) :=
  room.reverse ++ bridge t ++ room.map (farRoom t)

theorem longSeed_trapped (t : ℕ) : Trapped adj (longSeed t) := by
  let f := farRoom t
  let families := rooms.map (List.map f)
  have c : ∀ p ∈ families, ∀ q ∈ rightMoves adj p, q ∈ families :=
    transport_closed adj adj f rooms rooms_closed (fun _ _ x _ y _ => (far_eq_adj t x y).symm)
  have e : ∀ p ∈ families, Sealed adj p := by
    apply transport_sealed adj adj f rooms rooms_sealed
    intro x z h
    refine ⟨f z,?_,far_sq _ _⟩
    have hh := far_eq_adj t x (f z)
    change adj (f x) (farRoom t (farRoom t z)) = adj x (f z) at hh
    rw [far_sq] at hh
    exact hh.symm.trans h
  have h := join_trapped adj rooms families (bridge t) rooms_nonempty
    (transport_nonempty f rooms rooms_nonempty) rooms_closed c rooms_sealed e
    (by
      intro p hp q hq x hx hx'
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      have left := near_bounds hp hx
      have right := far_bounds hv hx'
      omega)
    (by
      intro x hx p hp hx'
      have h₁ := bridge_bounds hx
      have h₂ := near_bounds hp hx'
      omega)
    (by
      intro x hx p hp hx'
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      have h₁ := bridge_bounds hx
      have h₂ := far_bounds hv hx'
      omega)
    room_mem (List.mem_map_of_mem (f := List.map f) room_mem)
  exact h

theorem longSeed_nodup (t : ℕ) : (longSeed t).Nodup := by
  apply List.nodup_append.mpr
  have hfar : Function.Injective (farRoom t) := fun _ _ h =>
    (far_sq _ _).symm.trans ((congrArg (farRoom t) h).trans (far_sq _ _))
  refine ⟨?_, room_nodup.map hfar, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr room_nodup, bridge_nodup t, ?_⟩
    intro x hx hi
    have hh := near_bounds room_mem (List.mem_reverse.mp hx)
    have hm := bridge_bounds hi
    omega
  · intro x h₁ h₂
    have hh := far_bounds room_mem h₂
    rcases List.mem_append.mp h₁ with hr|hb
    · have h := near_bounds room_mem (List.mem_reverse.mp hr); omega
    · have h := bridge_bounds hb; omega

theorem longSeed_bounds (t : ℕ) (x : V 0) (h : x ∈ longSeed t) :
    -6*(t:ℤ)-10 ≤ height x ∧ height x ≤ 9 := by
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · have := near_bounds room_mem (List.mem_reverse.mp h); omega
    · have := bridge_bounds h; omega
  · have := far_bounds room_mem h; omega

theorem longSeed_length (t : ℕ) : (longSeed t).length = 106+36*t := by
  simp [longSeed,room_length,bridge_length]; omega

theorem stitch {α : Type} {R : α → α → Prop} {l mid r : List α} {x y : α}
    (hl : (l++[x]).Chain' R) (hm : ([x]++mid++[y]).Chain' R) (hr : (y::r).Chain' R) :
    ((l++[x])++mid++(y::r)).Chain' R := by
  have a := (List.chain'_split (a:=y) (l₁:=[x]++mid) (l₂:=r)).2 ⟨hm,hr⟩
  have b := (List.chain'_split (a:=x) (l₁:=l) (l₂:=mid++(y::r))).2 ⟨hl,by simpa using a⟩
  simpa [List.append_assoc] using b

theorem longSeed_chain (t : ℕ) : (longSeed t).Chain' (fun x y => adj x y = true) := by
  have hleft : room.reverse.Chain' (fun x y => adj x y = true) :=
    List.chain'_reverse.mpr (room_chain.imp (fun _ _ h => adj_symm h))
  have hright : (room.map (farRoom t)).Chain' (fun x y => adj x y = true) := List.chain'_map_of_chain' (farRoom t)
    (fun x y (h : adj x y = true) => (far_eq_adj t x y).trans h) room_chain
  obtain ⟨r,hr⟩ : ∃ r, room = (0,0)::r := List.head?_eq_some_iff.mp room_head
  rw [hr,List.reverse_cons] at hleft
  rw [hr,List.map_cons] at hright
  have hc : ([(0,0)] ++ bridge t ++ [farRoom t (0,0)]).Chain' (fun x y => adj x y = true) := by
    have he : farRoom t (0,0) = (-6*(t:ℤ)-1,5) := by
      apply Prod.ext
      · change -(6*(t:ℤ))+(-1-0) = -6*(t:ℤ)-1; ring
      · rfl
    rw [he]; exact corridor_chain t
  simpa [longSeed,hr] using stitch hleft hc hright


/-- The near-spanning witness has a corridor of six layers per unit of t. -/
def longWitness (t : ℕ) : List (V (6*t+20)) := (longSeed t).map (reduce (6*t+20))

private theorem long_injective (t : ℕ) :
    ∀ x ∈ longSeed t, ∀ y ∈ longSeed t, reduce (6*t+20) x = reduce (6*t+20) y → x = y := by
  intro x hx y hy he
  have bx := longSeed_bounds t x hx
  have by' := longSeed_bounds t y hy
  apply band_inj (-6*(t:ℤ)-10) _ _ he <;> push_cast <;> omega

/-- This simple path misses fourteen vertices. Every finite sequence of
rotations at either endpoint still has both endpoints sealed. -/
theorem nearSpanningCounterexample (t : ℕ) :
    (longWitness t).Nodup ∧ (longWitness t).Chain' (fun x y => adj x y = true) ∧
    (longWitness t).length = 106+36*t ∧ (longWitness t).length+14 = 6*(6*t+20) ∧
    Trapped adj (longWitness t) := by
  have hl : (longWitness t).length = 106+36*t := by simp [longWitness,longSeed_length]
  refine ⟨(longSeed_nodup t).map_on (long_injective t),
    List.chain'_map_of_chain' _ (fun _ _ h => reduce_adj _ h) (longSeed_chain t),
    hl,by rw [hl]; omega, ?_⟩
  exact map_trapped adj adj _ _ (longSeed_trapped t) (long_injective t)
    (fun _ _ h => reduce_adj _ h) (local_onto _)

end CubicTrap
