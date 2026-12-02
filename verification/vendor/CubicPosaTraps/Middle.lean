import Band
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace CubicTrap

private def brick : List (V 0) :=
  [(-1,5),(-1,3),(-2,1),(-2,0),(-1,2),(-1,4),(-2,3),(-2,5),(-1,0),(-1,1),(-2,4),(-2,2),
   (-3,0),(-3,1),(-4,4),(-4,2),(-3,5),(-3,3),(-4,1),(-4,0),(-3,2),(-3,4),(-4,3),(-4,5),
   (-5,2),(-5,4),(-6,3),(-6,5),(-5,0),(-5,1),(-6,4),(-6,2),(-5,5),(-5,3),(-6,1),(-6,0)]

private def lowerSix (x : V 0) : V 0 := (show ℤ from height x - 6,x.2)

private theorem lower_inj : Function.Injective lowerSix := by
  intro x y h
  apply Prod.ext
  · have h₁ := congrArg (fun w : V 0 => height w) h
    change height x - 6 = height y - 6 at h₁
    change height x = height y
    omega
  · have h₂ := congrArg (fun w : V 0 => w.2) h
    exact h₂

private theorem lower_adj {x y : V 0} (h : adj x y = true) :
    adj (lowerSix x) (lowerSix y) = true := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl rfl)
  · apply adj_iff.mpr; right; left
    exact Prod.ext (by change (height x + 1) - 6 = (height x - 6) + 1; omega) rfl
  · apply adj_iff.mpr; right; right
    exact Prod.ext (by change (height x - 1) - 6 = (height x - 6) - 1; omega) rfl

def bridge : ℕ → List (V 0)
  | 0 => []
  | t+1 => brick ++ (bridge t).map lowerSix

private theorem brick_nodup : brick.Nodup := by decide
private theorem brick_chain : brick.Chain' (fun x y => adj x y = true) := by decide
private theorem brick_bounds : ∀ x ∈ brick, -6 ≤ height x ∧ height x ≤ -1 := by decide

theorem bridge_length (t : ℕ) : (bridge t).length = 36*t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bridge,List.length_append,List.length_map,ih]; change 36+36*t=36*(t+1); omega

theorem bridge_bounds {t : ℕ} {x : V 0} (hx : x ∈ bridge t) :
    -(6*(t:ℤ)) ≤ height x ∧ height x ≤ -1 := by
  induction t generalizing x with
  | zero => simp [bridge] at hx
  | succ t ih =>
    rcases List.mem_append.mp hx with h|h
    · have := brick_bounds x h; push_cast; omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have := ih hy; change -(6*((t+1:ℕ):ℤ)) ≤ height y-6 ∧ height y-6 ≤ -1
      push_cast; omega

theorem bridge_nodup (t : ℕ) : (bridge t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih =>
    apply List.nodup_append.mpr
    refine ⟨brick_nodup,ih.map lower_inj,?_⟩
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
    have := bridge_bounds hy
    have := (brick_bounds _ hx).1
    change -6 ≤ height y - 6 at this
    omega

private def base (t : ℕ) : V 0 := (show ℤ from -6*(t:ℤ)-1,5)
private def bridgeTail (t : ℕ) := bridge t ++ [base t]

private theorem lower_base (t : ℕ) : lowerSix (base t) = base (t+1) := by
  exact Prod.ext (by change -6*(t:ℤ)-1-6 = -6*((t+1:ℕ):ℤ)-1; push_cast; omega) rfl

private theorem tail_succ (t : ℕ) :
    bridgeTail (t+1) = brick ++ (bridgeTail t).map lowerSix := by
  simp [bridgeTail,bridge,List.map_append,lower_base]

private theorem tail_head (t : ℕ) : (bridgeTail t).head? = some (-1,5) := by
  cases t with
  | zero => rfl
  | succ t => rw [tail_succ]; rfl

private theorem tail_chain (t : ℕ) : (bridgeTail t).Chain' (fun x y => adj x y = true) := by
  induction t with
  | zero => exact List.chain'_singleton _
  | succ t ih =>
    rw [tail_succ]
    apply List.chain'_append.mpr
    refine ⟨brick_chain,List.chain'_map_of_chain' _ (fun _ _ h => lower_adj h) ih,?_⟩
    intro x hx y hy
    have hx' : some ((-6,0) : V 0) = some x := hx
    have hh : ((bridgeTail t).map lowerSix).head? = some ((-7,5) : V 0) := by
      rw [List.head?_map,tail_head]; rfl
    rw [hh] at hy
    have hy' : some ((-7,5) : V 0) = some y := hy
    obtain rfl := Option.some.inj hx'
    obtain rfl := Option.some.inj hy'
    decide

def corridor (t : ℕ) : List (V 0) :=
  [(0,0)] ++ bridge t ++ [base t]

theorem corridor_chain (t : ℕ) : (corridor t).Chain' (fun x y => adj x y = true) := by
  change ([(0,0)] ++ bridgeTail t).Chain' _
  apply List.chain'_append.mpr
  refine ⟨List.chain'_singleton _,tail_chain t,?_⟩
  intro x hx y hy
  have hx' : some ((0,0) : V 0) = some x := hx
  rw [tail_head] at hy
  have hy' : some ((-1,5) : V 0) = some y := hy
  obtain rfl := Option.some.inj hx'
  obtain rfl := Option.some.inj hy'
  decide

theorem corridor_eq (t : ℕ) :
    corridor t = [(0,0)] ++ bridge t ++ [(((show ℤ from -6*(t:ℤ)-1),5) : V 0)] := rfl

private theorem brick_full (j : ℤ) (i : Fin 6) (h₁ : -6 ≤ j) (h₂ : j ≤ -1) :
    ((j,i) : V 0) ∈ brick := by
  interval_cases j <;> fin_cases i <;> decide

theorem mem_bridge_iff {t : ℕ} {x : V 0} :
    x ∈ bridge t ↔ -(6*(t:ℤ)) ≤ height x ∧ height x ≤ -1 := by
  refine ⟨bridge_bounds,?_⟩
  induction t generalizing x with
  | zero => intro h; push_cast at h; omega
  | succ t ih =>
    rintro ⟨hl,hu⟩
    by_cases h : -6 ≤ height x
    · exact List.mem_append_left _ (brick_full (height x) x.2 h hu)
    · let y : V 0 := ((show ℤ from height x+6),x.2)
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨y,ih ?_,?_⟩
      · change -(6*(t:ℤ)) ≤ height x+6 ∧ height x+6 ≤ -1
        push_cast at hl
        omega
      · apply Prod.ext
        · change height x + 6 - 6 = height x; omega
        · rfl

theorem corridor_nodup (t : ℕ) : (corridor t).Nodup := by
  change (((0,0) : V 0) :: (bridge t ++ [base t])).Nodup
  apply List.nodup_cons.mpr
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · have hh := (bridge_bounds h).2
      change (0 : ℤ) ≤ -1 at hh
      omega
    · have he : ((0,0) : V 0) = base t := List.mem_singleton.mp h
      have hh := congrArg height he
      change (0 : ℤ) = -6*(t:ℤ)-1 at hh
      omega
  · apply List.nodup_append.mpr
    refine ⟨bridge_nodup t,List.nodup_singleton _,?_⟩
    intro x hx hb
    have he : x = base t := List.mem_singleton.mp hb
    have hh := (bridge_bounds hx).1
    rw [he] at hh
    change -(6*(t:ℤ)) ≤ -6*(t:ℤ)-1 at hh
    omega

theorem corridor_head (t : ℕ) : (corridor t).head? = some (0,0) := rfl

theorem corridor_last (t : ℕ) :
    (corridor t).getLast? = some (((show ℤ from -6*(t:ℤ)-1),5) : V 0) := by
  rw [corridor_eq,List.getLast?_append]
  rfl

end CubicTrap
