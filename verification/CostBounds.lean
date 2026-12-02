import HeightWeight
import PositionalBound
import DeleteVertex

namespace PosaExchange
open CubicTrap

def exposes {m : ℕ} (v : V m) (p : List (V m)) : Prop :=
  (∃ a ∈ p.head?, adj v a = true) ∨ (∃ b ∈ p.getLast?, adj v b = true)

private theorem ends_zero {m : ℕ} (even : 2 ∣ m) (p : List (V m))
    (ha : ∀ a ∈ p.head?, a.1.val ≤ 19) (hb : ∀ b ∈ p.getLast?, b.1.val ≤ 19) :
    ends (weight even) p = 0 := by
  unfold ends
  cases h : p.head? <;> cases h' : p.getLast? <;>
    simp_all [weight, tent_zero]

private theorem far_ends (t : ℕ) {v : V (12*t+26)}
    (hv : v.1.val = 6*t+21) (q : List (V (12*t+26)))
    (hc : q.Chain' (fun x y => adj x y = true)) (odd : q.length % 2 = 1)
    (ex : exposes v q) (even : 2 ∣ (12*t+26)) :
    6*(t:ℤ)+1 ≤ |ends (weight even) q| := by
  have hne : q ≠ [] := by rintro rfl; simp at odd
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr hne)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
  have hsign := odd_end_sign (sign even) q a b (hc.imp (fun _ _ h => opposite even h)) odd ha hb
  have deep : 6*(t:ℤ)+1 ≤ tent (12*t+26) a.1.val ∨ 6*(t:ℤ)+1 ≤ tent (12*t+26) b.1.val := by
    rcases ex with ⟨x,hx,had⟩|⟨x,hx,had⟩
    · have hxa : x=a := by simpa [ha,eq_comm] using hx
      exact .inl (hxa ▸ deep_neighbour t hv had)
    · have hxb : x=b := by simpa [hb,eq_comm] using hx
      exact .inr (hxb ▸ deep_neighbour t hv had)
  have h₁ := tent_nonneg (12*t+26) a.1.val
  have h₂ := tent_nonneg (12*t+26) b.1.val
  unfold ends
  rw [ha,hb]
  change 6*(t:ℤ)+1 ≤ |sign even a * tent _ a.1.val + sign even b * tent _ b.1.val|
  rw [← hsign,← mul_add,abs_mul]
  have hs : |sign even a| = 1 := by unfold sign; split <;> decide
  rw [hs,one_mul,abs_of_nonneg (add_nonneg h₁ h₂)]
  omega

/-- A path confined at both ends to levels 0--19 needs a linearly large
exchange before the central hole can become adjacent to an endpoint. -/
theorem required_exchange (t k : ℕ) {v : V (12*t+26)} (hv : v.1.val = 6*t+21)
    {p q : List (V (12*t+26))} (hp : p.Chain' (fun x y => adj x y = true))
    (hq : q.Chain' (fun x y => adj x y = true)) (pq : p.Perm q)
    (odd : q.length % 2 = 1) (ha : ∀ a ∈ p.head?, a.1.val ≤ 19)
    (hb : ∀ b ∈ p.getLast?, b.1.val ≤ 19) (ex : exposes v q) (h : AtMost k p q) :
    3*t+1 ≤ k := by
  have even : 2 ∣ (12*t+26) := ⟨6*t+13,by omega⟩
  have hd := endpoint_bound (weight even) (E := fun x y => adj x y = true)
    (fun _ _ e => weight_edge (by omega) even e) hp hq pq h
  rw [ends_zero even p ha hb,sub_zero] at hd
  have hh := far_ends t hv q hq odd ex even
  omega

theorem edges_card {α : Type} : ∀ p : List α, (SharpRepair.edges p).card = p.length-1
  | [] => rfl
  | [_] => rfl
  | x::y::ys => by simp [SharpRepair.edges,Multiset.card_add,edges_card (y::ys)]

theorem replace_all {α : Type} {p q : List α} (h : p.Perm q) :
    AtMost (p.length-1) p q := by
  refine ⟨0,_,_,(zero_add _).symm,(zero_add _).symm,?_,?_⟩
  · simp [edges_card]
  · simp [edges_card,h.length_eq]

end PosaExchange
