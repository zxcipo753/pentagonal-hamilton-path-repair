import Mathlib.FieldTheory.Finite.Basic

namespace CubicTrap.HaarPentagon

/-- In a prime cyclic bipartite group any two distinct shifts generate a
spanning alternating cycle. Here the conclusion is expressed as closure,
avoiding any choice of an ordering of that cycle. -/
theorem prime_pair_transitive {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ne : a≠b)
    (S : Set (Bool × ZMod p)) (nonempty : S.Nonempty)
    (fwd : ∀ x, (false,x)∈S → (true,x+a)∈S)
    (backA : ∀ x, (true,x)∈S → (false,x-a)∈S)
    (backB : ∀ x, (true,x)∈S → (false,x-b)∈S) :
    ∀ v, v∈S := by
  have start : ∃ x, (false,x)∈S := by
    obtain ⟨⟨s,x⟩,h⟩ := nonempty
    cases s with
    | false => exact ⟨x,h⟩
    | true => exact ⟨_,backA x h⟩
  obtain ⟨x,hx⟩ := start
  let d := a-b
  have nz : d≠0 := sub_ne_zero.mpr ne
  have ff (z : ZMod p) (h : (false,z)∈S) : (false,z+d)∈S := by
    simpa [d,add_sub_assoc] using backB (z+a) (fwd z h)
  have mul (k : ℕ) : (false,x+(k:ZMod p)*d)∈S := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [Nat.cast_succ,add_mul,add_assoc] using ff _ ih
  have any (y : ZMod p) : (false,y)∈S := by
    have reach := mul (((y-x)/d).val)
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ nz] at reach
    simpa using reach
  rintro ⟨s,y⟩
  cases s with
  | false => exact any y
  | true => simpa using fwd (y-a) (any (y-a))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_pair_transitive
