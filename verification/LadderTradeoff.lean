import LadderSpeed
import LadderSnake
import ExchangeAfter

namespace CubicTrap.Alternating.CyclicLadder
open Posa PosaExchange

private def polarity (par : ZMod 2) (side : Bool) : ℤ :=
  if par + (if side then 1 else 0) = 0 then 1 else -1

private def sgn {m : ℕ} (ev : 2 ∣ m) (x : Vertex m) : ℤ :=
  polarity (ZMod.castHom ev (ZMod 2) x.1) x.2
private def wt {m : ℕ} (ev : 2 ∣ m) (x : Vertex m) := sgn ev x * ringHeight x

private theorem unit_sign {m : ℕ} (ev : 2 ∣ m) (x : Vertex m) : |sgn ev x| = 1 := by
  unfold sgn polarity
  split <;> split <;> decide

private theorem sign_step {m : ℕ} (ev : 2 ∣ m) (x y : Vertex m)
    (h : adj (fun _ => false) x y = true) : sgn ev y = -sgn ev x := by
  have flip : ∀ (z : ZMod 2) (b : Bool), polarity z (!b) = -polarity z b := by decide
  have add : ∀ (z : ZMod 2) (b : Bool), polarity (z+1) b = -polarity z b := by decide
  have sub : ∀ (z : ZMod 2) (b : Bool), polarity (z-1) b = -polarity z b := by decide
  rcases (adj_iff ..).mp h with rfl|rfl|rfl
  · exact flip _ _
  · change polarity ((ZMod.castHom ev (ZMod 2)) (x.1+1)) x.2 = _
    rw [map_add,map_one]; exact add _ _
  · change polarity ((ZMod.castHom ev (ZMod 2)) (x.1-1)) x.2 = _
    rw [map_sub,map_one]; exact sub _ _

private theorem wt_edge {m : ℕ} (ev : 2 ∣ m) (hm : 2 ≤ m) (x y : Vertex m)
    (h : adj (fun _ => false) x y = true) : |wt ev x+wt ev y| ≤ 1 := by
  unfold wt
  rw [sign_step ev _ _ h]
  rw [show sgn ev x * ringHeight x + -sgn ev x * ringHeight y =
    sgn ev x * (ringHeight x-ringHeight y) by ring,abs_mul,unit_sign,one_mul]
  exact ringHeight_lip hm _ _ _ h

private theorem height_nonneg {m : ℕ} [NeZero m] (x : Vertex m) : 0 ≤ ringHeight x := by
  have := ZMod.val_lt x.1
  unfold ringHeight
  omega

private theorem end_magnitudes {m : ℕ} [NeZero m] (ev : 2 ∣ m) {p : List (Vertex m)}
    (legal : p.Chain' (fun x y => adj (fun _ => false) x y = true)) (odd : p.length % 2 = 1)
    {a b : Vertex m} (first : p.head? = some a) (last : p.getLast? = some b) :
    |ends (wt ev) p| = ringHeight a + ringHeight b := by
  have hs := odd_end_sign (sgn ev) p a b (legal.imp (fun x y h => sign_step ev x y h)) odd first last
  unfold ends
  rw [first,last]
  change |sgn ev a*ringHeight a+sgn ev b*ringHeight b| = _
  rw [← hs,← mul_add,abs_mul,unit_sign,one_mul,abs_of_nonneg (add_nonneg (height_nonneg _) (height_nonneg _))]

private theorem far_heights (r : ℕ) (x : Vertex (2*r+2)) :
    (x.1=(r : ZMod _) → ringHeight x=r) ∧
    (x.1= -((r+1 : ℕ) : ZMod _) → ringHeight x=(r+1 : ℕ)) := by
  have hr : r < 2*r+2 := by omega
  have hs : r+1 < 2*r+2 := by omega
  constructor
  · intro col; simp only [ringHeight,col,ZMod.val_natCast_of_lt hr]; push_cast; omega
  · intro col
    have same : ((r+1 : ℕ) : ZMod (2*r+2)) = -((r+1 : ℕ) : ZMod (2*r+2)) := by
      have z : ((2*r+2 : ℕ) : ZMod (2*r+2)) = 0 := ZMod.natCast_self _
      push_cast at z ⊢; linear_combination z
    rw [← same] at col
    simp only [ringHeight,col,ZMod.val_natCast_of_lt hs]; push_cast; omega

/-- Even after arbitrary initial rotations, a simultaneous k-edge exchange,
and post-exchange rotations, two originally remote endpoints impose a linear
lower bound on the sum of the three operation budgets. -/
theorem even_prism_tradeoff (r : ℕ) {p a b q : List (Vertex (2*r+2))}
    {x y z : Vertex (2*r+2)} {u k s : ℕ}
    (hp : p.Chain' (fun x y => adj (fun _ => false) x y = true)) (odd : p.length % 2 = 1)
    (first : p.head? = some x) (last : p.getLast? = some y)
    (far : (x.1=(r : ZMod _) ∧ y.1= -((r+1 : ℕ) : ZMod _)) ∨
      (y.1=(r : ZMod _) ∧ x.1= -((r+1 : ℕ) : ZMod _)))
    (pre : Rotations (adj (fun _ => false)) u p a) (same : a.Perm b)
    (exchange : AtMost k a b) (hb : b.Chain' (fun x y => adj (fun _ => false) x y = true))
    (post : Rotations (adj (fun _ => false)) s b q)
    (endz : IsEnd q z) (near : adj (fun _ => false) (0,false) z = true) :
    r-1 ≤ 2*(u+k+s) := by
  letI : NeZero (2*r+2) := ⟨by omega⟩
  have ev : 2 ∣ (2*r+2) := ⟨r+1,by omega⟩
  have hm : 2 ≤ 2*r+2 := by omega
  have equiv := (reach_perm pre.reach).symm.trans (same.trans (reach_perm post.reach).symm)
  have hq := reach_path (symm _) hb post.reach
  have hd := endpoint_bound (wt ev) (E := fun i j => adj (fun _ => false) i j = true)
    (wt_edge ev hm) hp hq equiv (budget_trans (budget_trans pre.budget exchange) post.budget)
  have initial : |ends (wt ev) p| = 2*(r:ℤ)+1 := by
    rw [end_magnitudes ev hp odd first last]
    rcases far with ⟨hx,hy⟩|⟨hy,hx⟩
    · rw [(far_heights r x).1 hx,(far_heights r y).2 hy]; omega
    · rw [(far_heights r x).2 hx,(far_heights r y).1 hy]; omega
  have oq : q.length%2=1 := equiv.length_eq ▸ odd
  have ne : q≠[] := by rintro rfl; simp at oq
  obtain ⟨x',hx'⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨y',hy'⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have cap (w : Vertex (2*r+2)) : ringHeight w ≤ (r:ℤ)+1 := by
    unfold ringHeight; push_cast; omega
  have nearCap : ringHeight z ≤ 1 := by
    have hh := abs_le.mp (ringHeight_lip hm _ (0,false) z near)
    have zero : ringHeight (((0 : ZMod (2*r+2)),false) : Vertex _) = 0 := by simp [ringHeight]; omega
    rw [zero] at hh; omega
  have final : |ends (wt ev) q| ≤ (r:ℤ)+2 := by
    rw [end_magnitudes ev hq oq hx' hy']
    rcases endz with h|h
    · have h' := Option.some.inj (hx'.symm.trans h); subst z; have := cap y'; omega
    · have h' := Option.some.inj (hy'.symm.trans h); subst z; have := cap x'; omega
  have tri := abs_add_le (ends (wt ev) q - ends (wt ev) p) (-ends (wt ev) q)
  rw [show ends (wt ev) q - ends (wt ev) p + -ends (wt ev) q = -ends (wt ev) p by ring,
    abs_neg,abs_neg,initial] at tri
  omega

/-- An explicit witness at every even prism width 2r+2. -/
theorem even_snake_tradeoff (r : ℕ) (hr : 1 ≤ r) {a b q : List (Vertex (2*r+2))}
    {z : Vertex (2*r+2)} {u k s : ℕ}
    (pre : Rotations (adj (fun _ => false)) u (evenSnake r) a) (same : a.Perm b)
    (exchange : AtMost k a b) (hb : b.Chain' (fun x y => adj (fun _ => false) x y = true))
    (post : Rotations (adj (fun _ => false)) s b q)
    (endz : IsEnd q z) (near : adj (fun _ => false) (0,false) z = true) :
    r-1 ≤ 2*(u+k+s) := by
  obtain ⟨x,y,hx,hy,cx,cy⟩ := even_snake_ends r hr
  apply even_prism_tradeoff r (even_snake_witness r hr).2.1 _ hx hy (Or.inl ⟨cx,cy⟩) pre same exchange hb post endz near
  rw [even_snake_length]; omega

/-- On the odd-width snake, pure rotations take at least (r-1)/2 steps. -/
theorem odd_snake_lower (r : ℕ) (hr : 1 ≤ r) {q : List (Vertex (2*r+1))} {n z}
    (rot : Rotations (adj (fun _ => false)) n (snake r) q) (endz : IsEnd q z)
    (near : adj (fun _ => false) (0,false) z = true) : r ≤ 2*n+1 := by
  obtain ⟨_,legal,_,endsAt⟩ := snake_witness r hr
  exact odd_prism_lower r hr legal endsAt rot endz near

end CubicTrap.Alternating.CyclicLadder
#print axioms CubicTrap.Alternating.CyclicLadder.even_prism_tradeoff

#print axioms CubicTrap.Alternating.CyclicLadder.even_snake_tradeoff

#print axioms CubicTrap.Alternating.CyclicLadder.odd_snake_lower
