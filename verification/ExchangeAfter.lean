import RotationCount

/-! A lower bound on the number of rotations performed after an exchange. -/
namespace CubicTrap.Alternating
open Posa PosaExchange CubicTrap.SharpRepair
variable {α : Type} {e : α → α → Bool}

private theorem of_balance {p q : List α} {k : ℕ}
    (d a : Multiset (Sym2 α)) (bal : edges p + a = edges q + d)
    (hd : d.card ≤ k) (ha : a.card ≤ k) : AtMost k p q := by
  classical
  let i := edges p ⊓ edges q
  refine ⟨i,edges p - i,edges q - i,?_,?_,?_,?_⟩
  · exact (add_tsub_cancel_of_le inf_le_left).symm
  · exact (add_tsub_cancel_of_le inf_le_right).symm
  · apply (Multiset.card_le_card ?_).trans hd
    apply tsub_le_iff_left.mpr
    apply Multiset.le_iff_count.mpr
    intro u
    have he := congrArg (Multiset.count u) bal
    simp only [Multiset.count_add] at he
    simp only [i,Multiset.count_add,Multiset.inf_eq_inter,Multiset.count_inter]
    omega
  · apply (Multiset.card_le_card ?_).trans ha
    apply tsub_le_iff_left.mpr
    apply Multiset.le_iff_count.mpr
    intro u
    have he := congrArg (Multiset.count u) bal
    simp only [Multiset.count_add] at he
    simp only [i,Multiset.count_add,Multiset.inf_eq_inter,Multiset.count_inter]
    omega

/-- Exchange budgets add under composition, even if the two changes undo some edges. -/
theorem budget_trans {k l : ℕ} {p q r : List α} (h : AtMost k p q) (g : AtMost l q r) :
    AtMost (k+l) p r := by
  obtain ⟨u,d₁,a₁,hp,hq,hd₁,ha₁⟩ := h
  obtain ⟨v,d₂,a₂,hq',hr,hd₂,ha₂⟩ := g
  have b₁ : edges p + a₁ = edges q + d₁ := by rw [hp,hq]; simp only [add_assoc,add_left_comm,add_comm]
  have b₂ : edges q + a₂ = edges r + d₂ := by rw [hq',hr]; simp only [add_assoc,add_left_comm,add_comm]
  apply of_balance (d₁+d₂) (a₁+a₂)
  · calc
      edges p + (a₁+a₂) = (edges p + a₁) + a₂ := by simp only [add_assoc,add_left_comm,add_comm]
      _ = (edges q + d₁) + a₂ := by rw [b₁]
      _ = (edges q + a₂) + d₁ := by simp only [add_assoc,add_left_comm,add_comm]
      _ = (edges r + d₂) + d₁ := by rw [b₂]
      _ = edges r + (d₁+d₂) := by simp only [add_assoc,add_left_comm,add_comm]
  · simpa using Nat.add_le_add hd₁ hd₂
  · simpa using Nat.add_le_add ha₁ ha₂

private theorem join_edges {a b : List α} {x y : α} (hx : a.getLast? = some x)
    (hy : b.head? = some y) : edges (a ++ b) = edges a + {s(x,y)} + edges b := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hy
  induction a with
  | nil => simp at hx
  | cons z zs ih =>
    cases zs with
    | nil =>
      have h : z = x := Option.some.inj hx
      subst x
      simp [edges]
    | cons u us =>
      change {s(z,u)} + edges ((u::us) ++ y::t) = ({s(z,u)} + edges (u::us)) + _ + _
      rw [ih hx]; simp only [add_assoc]

private theorem budget_refl (p : List α) (k : ℕ) : AtMost k p p :=
  ⟨edges p,0,0,by simp,by simp,by simp,by simp⟩

/-- A right rotation preserves all undirected edges except possibly one. -/
theorem right_rotation_budget {p q : List α} (h : q ∈ rightMoves e p) : AtMost 1 p q := by
  unfold rightMoves at h
  split at h
  · simp at h
  · obtain ⟨l,x,r,rfl,_,rfl⟩ := turnsFrom_iff.mp h
    cases r with
    | nil => exact budget_refl _ _
    | cons y ys =>
      let z := (y::ys).getLast (by simp)
      have hz : (y::ys).getLast? = some z := List.getLast?_eq_getLast _
      have hzr : (y::ys).reverse.head? = some z := by rw [List.head?_reverse]; exact hz
      have hx : (l ++ [x]).getLast? = some x := by simp
      have eq₁ := join_edges hx (show (y::ys).head? = some y from rfl)
      have eq₂ := join_edges hx hzr
      rw [reverse_edges] at eq₂
      refine ⟨edges (l ++ [x]) + edges (y::ys),{s(x,y)},{s(x,z)},?_,?_,by simp,by simp⟩
      · simpa only [List.append_assoc,List.singleton_append,add_assoc,add_left_comm,add_comm] using eq₁
      · simpa only [List.append_assoc,List.singleton_append,add_assoc,add_left_comm,add_comm] using eq₂

private theorem budget_reverse {k : ℕ} {p q : List α} (h : AtMost k p q) :
    AtMost k p.reverse q.reverse := by
  simpa only [AtMost,reverse_edges] using h

theorem Rotations.budget {s : ℕ} {p q : List α} (h : Rotations e s p q) : AtMost s p q := by
  induction h with
  | start => exact budget_refl _ _
  | right _ step ih => exact budget_trans ih (right_rotation_budget step)
  | left _ step ih =>
    have h := budget_reverse (right_rotation_budget step)
    rw [List.reverse_reverse] at h
    exact budget_trans ih h

/-- After any initial rotations, an exchange of at most k edges and s further
rotations exposing the hole have total cost at least 3t+1. -/
theorem post_rotation_lower (t k s : ℕ) {a b c : List (V (TwoExchange.modulus t))}
    (hstart : Reach adj (TwoExchange.witness t) a) (same : a.Perm b)
    (swap : AtMost k a b) (chain : b.Chain' (fun x y => adj x y = true))
    (rot : Rotations adj s b c) (ex : exposes (TwoExchange.hole t) c) : 3*t+1 ≤ k+s :=
  linear_lower t (k+s) ⟨a,c,hstart,same.trans (reach_perm rot.reach).symm,
    reach_path (fun _ _ h => adj_symm h) chain rot.reach,budget_trans swap rot.budget,ex⟩

end CubicTrap.Alternating

#print axioms CubicTrap.Alternating.post_rotation_lower
