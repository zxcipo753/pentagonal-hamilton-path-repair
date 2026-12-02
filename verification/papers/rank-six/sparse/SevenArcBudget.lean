import CycleSignBalance

namespace CubicTrap.PentagonFactor.CycleFlow
open private swept sign swept_reached unwrapped from CycleSignBalance

/-- The five interior sites of an open six-edge circuit have a telescoping
weight inequality. At budget eleven both bits at its branching site must be
absent in every attainable state at either neighbour of that site. -/
theorem six_arc_budget (At : Fin 6 → Mask 3 → Prop) (w : Fin 6 → ℕ) (leaf : ℕ)
    (cap : (∑j,w j)+leaf≤11) (branch : 2≤w 0)
    (step : ∀ j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (base : ∀ j, j≠0 → 1≤w j)
    (thin : ∀ j x, At j x → j≠0 → w j≤1 → x j=false ∧ x (j-1)=false)
    (peak : ∀ j x, At j x → j≠0 → x j=true → x (j-1)=true → 3≤w j)
    {j : Fin 6} {x : Mask 3} (near : j=1 ∨ j=5) (here : At j x) :
    w 0=2 ∧ leaf=0 ∧ x 0=false ∧ x 5=false := by
  have atOne (a : Mask 3) (start : At 1 a) : w 0=2 ∧ leaf=0 ∧ a 0=false ∧ a 5=false := by
    let q := sign a
    have charge (k : Fin 6) (off : k≠0) : 2+(q (k-1)).toNat ≤ w k+(q k).toNat := by
      have reached := swept_reached At (fun v x hx nv => (step v x hx nv).1) a start k off
      obtain ⟨right,left⟩ := unwrapped a off
      have atLeast := base k off
      have small := thin k _ reached off
      have both := peak k _ reached off
      change 2+(sign a (k-1)).toNat ≤ w k+(sign a k).toNat
      rw [right,left]
      have arithmetic (l r : Bool) (t : ℕ) (one : 1≤t)
          (low : t≤1 → r=false ∧ l=false) (high : r=true → l=true → 3≤t) :
          2+l.toNat ≤ t+(!r).toNat := by
        cases r <;> cases l <;> simp_all <;> omega
      exact arithmetic _ _ _ atLeast small both
    have c1 := charge 1 (by decide)
    have c2 := charge 2 (by decide)
    have c3 := charge 3 (by decide)
    have c4 := charge 4 (by decide)
    have c5 := charge 5 (by decide)
    change 2+(q 0).toNat ≤ w 1+(q 1).toNat at c1
    change 2+(q 1).toNat ≤ w 2+(q 2).toNat at c2
    change 2+(q 2).toNat ≤ w 3+(q 3).toNat at c3
    change 2+(q 3).toNat ≤ w 4+(q 4).toNat at c4
    change 2+(q 4).toNat ≤ w 5+(q 5).toNat at c5
    have sum : (∑j,w j)= w 0+(w 1+(w 2+(w 3+(w 4+(w 5+0))))) := by
      simp [Fin.sum_univ_succ]
    have total := cap
    rw [sum] at total
    clear sum cap
    have q0 : q 0=a 0 := by simp [q,sign]
    have q5 : q 5= !a 5 := by simp [q,sign]
    rw [q0] at c1
    rw [q5] at c5
    cases a0 : a 0 <;> cases a5 : a 5 <;> rw [a0] at c1 <;> rw [a5] at c5 <;>
      simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,Bool.toNat_true] at c1 c5 <;>
      simp <;> omega
  rcases near with rfl|rfl
  · exact atOne x here
  · let x4 := flip x 4
    let x3 := flip x4 3
    let x2 := flip x3 2
    let x1 := flip x2 1
    have h4 : At 4 x4 := (step 5 x here (by decide)).2
    have h3 : At 3 x3 := (step 4 x4 h4 (by decide)).2
    have h2 : At 2 x2 := (step 3 x3 h3 (by decide)).2
    have h1 : At 1 x1 := (step 2 x2 h2 (by decide)).2
    obtain ⟨bw,fw,lo,hi⟩ := atOne x1 h1
    exact ⟨bw,fw,by simpa [x1,x2,x3,x4,flip] using lo,
      by simpa [x1,x2,x3,x4,flip] using hi⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.six_arc_budget
