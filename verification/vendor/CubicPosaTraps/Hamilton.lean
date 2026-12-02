import Graph
import Mathlib.Logic.Equiv.Fin.Basic

/-! A spanning cycle for m = 2 modulo 3 and a two-colouring for even m. -/
namespace CubicTrap

def labelParity : Fin 6 → ZMod 2 := ![0,1,0,1,1,0]

def vertexColor {m : ℕ} (hm : 2 ∣ m) (v : V m) : ZMod 2 :=
  ZMod.castHom hm (ZMod 2) v.1 + labelParity v.2

theorem validColor {m : ℕ} (hm : 2 ∣ m) {x y : V m} (h : adj x y = true) :
    vertexColor hm x ≠ vertexColor hm y := by
  have ha : ∀ i, labelParity (A i) = labelParity i + 1 := by decide
  have hb : ∀ i, labelParity (B i) = labelParity i := by decide
  have hc : ∀ i, labelParity (C i) = labelParity i := by decide
  rcases adj_iff.mp h with rfl|rfl|rfl
  · simp [vertexColor, flip, ha, ← add_assoc]
  · simp only [vertexColor, up, hb, map_add, map_one]
    simp [add_right_comm]
  · simp only [vertexColor, down, hc, map_sub, map_one]
    intro he
    have hn : (1 : ZMod 2) = 0 := by linear_combination he
    exact one_ne_zero hn

private def ascends (r : Fin 6) : Bool := r.val % 2 == 0

/-- Rows of the six longitudinal segments, indexed by time modulo three. -/
private def routeLabel (r : Fin 6) (t : Fin 3) : Fin 6 :=
  (![![0,4,5,1,2,3], ![2,3,0,4,5,1], ![5,1,2,3,0,4]] :
    Fin 3 → Fin 6 → Fin 6) t r

private theorem route_rules :
    (∀ r t, ascends r = true → routeLabel r (t+1) = B (routeLabel r t)) ∧
    (∀ r t, ascends r = false → routeLabel r (t+1) = C (routeLabel r t)) ∧
    (∀ r, routeLabel (r+1) 0 = A (routeLabel r 1)) ∧
    (∀ r, ascends (r+1) = !(ascends r)) ∧
    (∀ r t, (labelParity (routeLabel r t) == 0) = ascends r) ∧
    (∀ t r s, routeLabel r t = routeLabel s t → r=s) := by decide

def cycleVertex {m : ℕ} (s : Fin 6 × Fin m) : V m :=
  (if ascends s.1 then 1+(s.2.val : ZMod m) else -(s.2.val : ZMod m),
   routeLabel s.1 (s.2.val : Fin 3))

private theorem cycle_bij {m : ℕ} [NeZero m] : Function.Bijective (@cycleVertex m) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨r,t⟩ ⟨s,u⟩ he
    have hl : routeLabel r (t.val : Fin 3) = routeLabel s (u.val : Fin 3) :=
      congrArg (fun v : V m => v.2) he
    have hd : ascends r = ascends s :=
      (route_rules.2.2.2.2.1 r _).symm.trans ((congrArg (fun i => labelParity i == 0) hl).trans (route_rules.2.2.2.2.1 s _))
    have hx := congrArg (fun v : V m => v.1) he
    simp only [cycleVertex,hd] at hx
    have heq : (t.val : ZMod m) = u.val := by
      cases e : ascends s <;> simpa [e] using hx
    have tu : t = u := by
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt t.isLt, ZMod.val_natCast_of_lt u.isLt] using congrArg ZMod.val heq
    subst u
    exact Prod.ext (route_rules.2.2.2.2.2 _ _ _ hl) rfl
  · simp [V, Fintype.card_prod, ZMod.card, Nat.mul_comm]

private def nextSeg {m : ℕ} [NeZero m] (s : Fin 6 × Fin m) : Fin 6 × Fin m :=
  if h : s.2.val+1 < m then (s.1, ⟨s.2.val+1,h⟩) else (s.1+1,0)

private theorem cycle_edge {m : ℕ} [NeZero m] (hm : m % 3 = 2)
    (s : Fin 6 × Fin m) : adj (cycleVertex s) (cycleVertex (nextSeg s)) = true := by
  rcases s with ⟨r,t⟩
  by_cases hi : t.val+1<m
  · cases hr : ascends r
    · apply adj_iff.mpr; right; right
      apply Prod.ext
      · simp [nextSeg,hi,cycleVertex,hr,down]; ring
      · simpa [nextSeg,hi,cycleVertex,down] using route_rules.2.1 r (t.val : Fin 3) hr
    · apply adj_iff.mpr; right; left
      apply Prod.ext
      · simp [nextSeg,hi,cycleVertex,hr,up]; ring
      · simpa [nextSeg,hi,cycleVertex,up] using route_rules.1 r (t.val : Fin 3) hr
  · have ht : t.val+1=m := by omega
    have hz : (t.val : ZMod m)+1=0 := by exact_mod_cast (show ((t.val+1 : ℕ) : ZMod m)=0 by rw [ht]; exact ZMod.natCast_self m)
    have hphase : (t.val : Fin 3) = 1 := by apply Fin.ext; change t.val%3=1; omega
    apply adj_iff.mpr; left; apply Prod.ext
    · cases hr : ascends r <;> simp [nextSeg,hi,cycleVertex,flip,route_rules.2.2.2.1,hr] <;> first | linear_combination hz | linear_combination -hz
    · simpa [nextSeg,hi,cycleVertex,flip,hphase] using route_rules.2.2.1 r


private theorem next_number {m : ℕ} [NeZero m] (s : Fin 6 × Fin m) :
    finProdFinEquiv (nextSeg s) = finProdFinEquiv s + 1 := by
  rcases s with ⟨r,t⟩
  apply Fin.ext
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht := t.isLt
  have hr := r.isLt
  have hmax : (r.val+1)*m ≤ 6*m := Nat.mul_le_mul_right m hr
  have hone : (1 : Fin (6*m)).val = 1 := by
    change 1 % (6*m) = 1; apply Nat.mod_eq_of_lt; omega
  simp only [Fin.val_add, hone, finProdFinEquiv_apply_val]
  by_cases hi : t.val+1 < m
  · have hsmall : t.val+m*r.val+1 < 6*m := by rw [Nat.add_mul, Nat.mul_comm r.val m] at hmax; omega
    change (nextSeg (r,t)).2.val + m*(nextSeg (r,t)).1.val = (t.val+m*r.val+1)%(6*m)
    simp [nextSeg, hi, Nat.mod_eq_of_lt hsmall, Nat.add_right_comm]
  · have hb : t.val+1=m := by omega
    have heq : t.val+m*r.val+1=(r.val+1)*m := by rw [Nat.add_mul]; nlinarith
    change (nextSeg (r,t)).2.val + m*(nextSeg (r,t)).1.val = (t.val+m*r.val+1)%(6*m)
    by_cases hlast : r.val+1<6
    · have hs := Nat.mul_lt_mul_of_pos_right hlast hm
      simp only [Nat.mod_eq_of_lt hs, heq, nextSeg, dif_neg hi, Fin.val_zero,
        Nat.zero_add, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlast]
      exact Nat.mul_comm _ _
    · have h6 : r.val+1=6 := by omega
      simp [nextSeg, hi, heq, h6, Fin.val_add]

/-- A cyclic ordering of all 6m vertices, with every successor adjacent. -/
theorem hamiltonCycle {m : ℕ} [NeZero m] (hm : m % 3 = 2) :
    ∃ f : Fin (6*m) ≃ V m, ∀ i, adj (f i) (f (i+1)) = true := by
  let e : Fin 6 × Fin m ≃ V m := Equiv.ofBijective cycleVertex cycle_bij
  refine ⟨finProdFinEquiv.symm.trans e, ?_⟩
  intro i
  obtain ⟨s, rfl⟩ := finProdFinEquiv.surjective i
  rw [← next_number s]
  simpa [e] using cycle_edge hm s

theorem hamiltonCycle20 :
    ∃ f : Fin (6*20) ≃ V 20, ∀ i, adj (f i) (f (i+1)) = true :=
  hamiltonCycle (by decide)

end CubicTrap
