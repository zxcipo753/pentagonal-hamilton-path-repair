import Band
import Room
import Transport
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace CubicTrap
open Posa

def other (m : ℕ) (x : V 0) := mirror (reduce m x)
def witness (m : ℕ) := (room.map (reduce m)).reverse ++ room.map (other m)

private theorem apart {m : ℕ} (hm : 20 ≤ m) {a b} (ha : a ∈ rooms)
    (hb : b ∈ rooms) : ∀ x ∈ a.map (reduce m), x ∉ b.map (other m) := by
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp hy
  exact opposite_bands hm (rooms_bounds a ha i hi) (rooms_bounds b hb j hj) hji.symm

private theorem other_onto (m) (x : V 0) (z : V m) (h : adj (other m x) z = true) :
    ∃ y, adj x y = true ∧ other m y = z := by
  have hz := mirror_adj_forward h
  simp only [other,mirror_sq] at hz
  obtain ⟨y,hy,he⟩ := local_onto m x _ hz
  exact ⟨y,hy,by simp [other,he,mirror_sq]⟩

theorem witness_trapped (m : ℕ) (hm : 20 ≤ m) : Trapped adj (witness m) := by
  let A := rooms.map (List.map (reduce m))
  let B := rooms.map (List.map (other m))
  have hc : ∀ p ∈ rooms, ∀ x ∈ p, ∀ y ∈ p, adj x y = adj (reduce m x) (reduce m y) :=
    fun p hp x hx y hy => room_adj_eq hm (rooms_bounds p hp x hx) (rooms_bounds p hp y hy)
  have hc' : ∀ p ∈ rooms, ∀ x ∈ p, ∀ y ∈ p, adj x y = adj (other m x) (other m y) :=
    fun p hp x hx y hy => (hc p hp x hx y hy).trans (mirror_adj _ _).symm
  have hab : ∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ a, x ∉ b := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact apart hm hi hj
  have h := join_trapped adj A B []
    (transport_nonempty _ _ rooms_nonempty) (transport_nonempty _ _ rooms_nonempty)
    (transport_closed _ _ _ _ rooms_closed hc) (transport_closed _ _ _ _ rooms_closed hc')
    (transport_sealed _ _ _ _ rooms_sealed (local_onto m))
    (transport_sealed _ _ _ _ rooms_sealed (other_onto m)) hab
    (by simp) (by simp)
    (List.mem_map_of_mem (f := List.map (reduce m)) room_mem)
    (List.mem_map_of_mem (f := List.map (other m)) room_mem)
  simpa [witness] using h

theorem witness_nodup (m : ℕ) (hm : 20 ≤ m) : (witness m).Nodup := by
  have inj : ∀ x ∈ room, ∀ y ∈ room, reduce m x = reduce m y → x = y := by
    intro x hx y hy
    have h1 : 0 ≤ height x ∧ height x ≤ 9 := rooms_bounds _ room_mem x hx
    have h2 : 0 ≤ height y ∧ height y ≤ 9 := rooms_bounds _ room_mem y hy
    apply band_inj 0 <;> omega
  apply List.nodup_append.mpr
  refine ⟨List.nodup_reverse.mpr (room_nodup.map_on inj),room_nodup.map_on ?_,?_⟩
  · intro x hx y hy he
    apply inj x hx y hy
    simpa only [other,mirror_sq] using congrArg mirror he
  · intro x hx hy
    exact apart hm room_mem room_mem x (List.mem_reverse.mp hx) hy

theorem witness_path (m : ℕ) : (witness m).Chain' (fun x y => adj x y = true) := by
  apply List.chain'_append.mpr
  constructor
  · apply List.chain'_reverse.mpr
    exact List.chain'_map_of_chain' (reduce m) (fun _ _ h => adj_symm (reduce_adj m h)) room_chain
  constructor
  · exact List.chain'_map_of_chain' (other m) (fun _ _ h => mirror_adj_forward (reduce_adj m h)) room_chain
  · intro x hx y hy
    simp only [List.getLast?_reverse, List.head?_map, room_head, Option.map_some,
      Option.mem_def, Option.some.injEq] at hx hy
    change some (reduce m (0,0)) = some x at hx
    change some (other m (0,0)) = some y at hy
    injection hx with hx
    injection hy with hy
    subst x
    subst y
    apply adj_iff.mpr
    right; right
    apply Prod.ext
    · simp [other,mirror,reduce,down]
    · change F 0 = C 0; decide

theorem witness_length (m) : (witness m).length = 106 := by simp [witness,room_length]

theorem counterexample (m : ℕ) (hm : 20 ≤ m) :
    (witness m).Nodup ∧ (witness m).Chain' (fun x y => adj x y = true) ∧
    (witness m).length = 106 ∧ (witness m).length < 6*m ∧ Trapped adj (witness m) := by
  refine ⟨witness_nodup m hm,witness_path m,witness_length m,?_,witness_trapped m hm⟩
  rw [witness_length]; omega

end CubicTrap
