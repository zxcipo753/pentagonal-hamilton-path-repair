import RotationCount

namespace CubicTrap.Alternating

/-- Consecutive columns are (a i,b i). The two rails run from a vertex
in one column to the opposite letter in the next. The hole is a 0. -/
structure LadderFrame {α : Type} (e : α → α → Bool) (a b : ℕ → α) (N : ℕ) : Prop where
  symm : ∀ x y, e x y = true → e y x = true
  rim : ∀ i, e (b i) (a i) = true
  ahead : ∀ i, e (b i) (a (i+1)) = true
  behind : ∀ i, e (b (i+1)) (a i) = true
  root : ∃ w, w ≠ a 1 ∧ (∀ y, e (b 0) y = true → y = a 0 ∨ y = a 1 ∨ y = w)
  neighbors : ∀ i y, e (b (i+1)) y = true → y = a i ∨ y = a (i+1) ∨ y = a (i+2)
  distinctB : ∀ i, b i ≠ b (i+1) ∧ b i ≠ b (i+2)
  below : ∀ i, b (i+2) ≠ a (i+1)
  present : ∀ i, i < N → a (i+1) ≠ a 0 ∧ b (i+1) ≠ a 0
  cover : ∀ x, x = a 0 ∨ x = b 0 ∨ ∃ i, i < N ∧ (x = a (i+1) ∨ x = b (i+1))
  root_ne : b 0 ≠ a 0
end CubicTrap.Alternating
