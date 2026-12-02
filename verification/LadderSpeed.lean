import LadderLocal
import CyclicLadder

namespace CubicTrap.Alternating
open Posa PosaExchange
variable {α : Type} {e : α → α → Bool}

private theorem end_rev {p : List α} {x : α} : IsEnd p.reverse x ↔ IsEnd p x := by
  simp only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm]

private theorem right_loss (f : α → ℤ)
    (lip : ∀ u v, e u v = true → |f u-f v| ≤ 1)
    {p q : List α} (legal : p.Chain' (fun u v => e u v = true)) (move : q ∈ rightMoves e p)
    {d : ℤ} (initial : ∀ a, IsEnd p a → d ≤ f a) :
    ∀ a, IsEnd q a → d-2 ≤ f a := by
  unfold rightMoves at move
  split at move
  · simp at move
  next z last =>
    obtain ⟨l,x,t,rfl,edge,rfl⟩ := turnsFrom_iff.mp move
    have old := initial z (Or.inr last)
    intro a ha
    rcases ha with ha|ha
    · have heads : (l ++ x :: t.reverse).head? = (l ++ x :: t).head? := by cases l <;> rfl
      have := initial a (Or.inl (heads.symm.trans ha))
      omega
    · cases t with
      | nil =>
        have hz : a=z := Option.some.inj (ha.symm.trans last)
        subst a
        omega
      | cons y ys =>
        have he : (l ++ x :: (y::ys).reverse).getLast? = some y := by
          rw [List.reverse_cons]
          simpa only [List.append_assoc,List.cons_append] using
            (List.getLast?_append_of_ne_nil (l ++ x :: ys.reverse) (show [y] ≠ [] by simp))
        have ya : y=a := Option.some.inj (he.symm.trans ha)
        subst a
        have hxy := (List.chain'_cons'.mp (List.chain'_append.mp legal).2.1).1 y rfl
        have h₁ := abs_le.mp (lip _ _ edge)
        have h₂ := abs_le.mp (lip _ _ hxy)
        omega

/-- Each rotation advances one endpoint through at most two graph edges. -/
theorem endpoint_speed (sym : ∀ x y, e x y = true → e y x = true) (f : α → ℤ)
    (lip : ∀ x y, e x y = true → |f x-f y| ≤ 1) {p q : List α} {n : ℕ} {d : ℤ}
    (legal : p.Chain' (fun x y => e x y = true)) (initial : ∀ x, IsEnd p x → d ≤ f x)
    (rot : Rotations e n p q) : ∀ x, IsEnd q x → d-2*(n:ℤ) ≤ f x := by
  induction rot with
  | start => simpa using initial
  | right pre mv ih =>
    have h := right_loss f lip (reach_path sym legal pre.reach) mv (ih legal initial)
    intro x hx
    have := h x hx
    omega
  | left pre mv ih =>
    have hc := List.chain'_reverse.mpr ((reach_path sym legal pre.reach).imp (fun x y h => sym x y h))
    have h := right_loss f lip hc mv (fun x hx => ih legal initial x (end_rev.mp hx))
    intro x hx
    have := h x (end_rev.mp hx)
    omega

namespace CyclicLadder

/-- The distance of a column from column zero around the cycle. -/
def ringHeight {m : ℕ} (x : Vertex m) : ℤ := min (x.1.val : ℤ) ((m:ℤ)-x.1.val)

private def ht (m j : ℕ) : ℤ := min (j : ℤ) ((m:ℤ)-j)

private theorem ht_up {m : ℕ} (hm : 2 ≤ m) (c : ZMod m) :
    |ht m (c+1).val - ht m c.val| ≤ 1 := by
  letI : NeZero m := ⟨by omega⟩
  have hlt := ZMod.val_lt c
  rw [ZMod.val_add,ZMod.val_one'' (n:=m) (by omega)]
  by_cases h : c.val+1<m
  · rw [Nat.mod_eq_of_lt h]; unfold ht; push_cast; rw [abs_le]; omega
  · have e : c.val+1=m := by omega
    rw [e,Nat.mod_self]; unfold ht; rw [abs_le]; omega

theorem ringHeight_lip {m : ℕ} (hm : 2 ≤ m) (σ : ZMod m → Bool)
    (x y : Vertex m) (h : adj σ x y = true) : |ringHeight x-ringHeight y| ≤ 1 := by
  rcases (adj_iff σ x y).mp h with rfl|rfl|rfl
  · simp [ringHeight,rung]
  · change |ht m x.1.val - ht m (x.1+1).val| ≤ 1
    rw [abs_sub_comm]; exact ht_up hm x.1
  · change |ht m x.1.val - ht m (x.1-1).val| ≤ 1
    simpa using ht_up hm (x.1-1)

private theorem height_at_far (r : ℕ) (hr : 1 ≤ r) (x : Vertex (2*r+1))
    (hx : x.1 = (r : ZMod (2*r+1)) ∨ x.1 = -(r : ZMod (2*r+1))) :
    ringHeight x = r := by
  have hlt : r < 2*r+1 := by omega
  have hv : ((r : ℕ) : ZMod (2*r+1)).val = r := ZMod.val_natCast_of_lt hlt
  rcases hx with hx|hx
  · simp only [ringHeight,hx,hv]; push_cast; omega
  · have sum : ((r+1 : ℕ) : ZMod (2*r+1)) = -(r : ZMod (2*r+1)) := by
      have zero : ((2*r+1 : ℕ) : ZMod (2*r+1)) = 0 := ZMod.natCast_self _
      push_cast at zero ⊢; linear_combination zero
    rw [← sum] at hx
    have hv' : ((r+1 : ℕ) : ZMod (2*r+1)).val = r+1 := ZMod.val_natCast_of_lt (by omega)
    simp only [ringHeight,hx,hv']; push_cast; omega

theorem odd_prism_lower (r : ℕ) (hr : 1 ≤ r) {p q : List (Vertex (2*r+1))} {n z}
    (legal : p.Chain' (fun x y => adj (fun _ => false) x y = true))
    (ends : ∀ x, IsEnd p x → x.1 = (r : ZMod _) ∨ x.1 = -(r : ZMod _))
    (rot : Rotations (adj (fun _ => false)) n p q) (endz : IsEnd q z)
    (atHole : adj (fun _ => false) (0,false) z = true) : r ≤ 2*n+1 := by
  let σ : ZMod (2*r+1) → Bool := fun _ => false
  have hm : 2 ≤ 2*r+1 := by omega
  have bound := endpoint_speed (symm σ) ringHeight (ringHeight_lip hm σ) legal
    (d := r) (fun x hx => le_of_eq (height_at_far r hr x (ends x hx)).symm) rot z endz
  have hf := abs_le.mp (ringHeight_lip hm σ (0,false) z atHole)
  have h0 : ringHeight (((0 : ZMod (2*r+1)),false) : Vertex _) = 0 := by simp [ringHeight]; omega
  rw [h0] at hf
  omega

end CyclicLadder
end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.CyclicLadder.odd_prism_lower
