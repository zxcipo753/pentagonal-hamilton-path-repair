import RankFiveWitness

namespace CubicTrap.HaarPentagon.RankFiveWitness
open RootMoves Alternating

private def vertex (k : ℕ) : Vertex 31 :=
  ((decide (155 ≤ k), ((k / 5 : ℕ) : ZMod 31)), (k : Fin 5))

private def splitAtPivot (P : List (Vertex 31)) (i : ℕ) :=
  P.take (i+1) ++ (P.drop (i+1)).reverse

private def first := splitAtPivot path 70
private def second := (splitAtPivot first.reverse 154).reverse
private def third := (splitAtPivot second.reverse 200).reverse
private def fourth := (splitAtPivot third.reverse 197).reverse

/-- The four pivots 214, 1, 177, 179 expose the matching partner of the hole. -/
theorem four_pivots :
    Rotations (adj 2) 4 path fourth ∧ fourth.head? = some (mate 2 hole) ∧
      fourth.getLast? = some (vertex 210) := by
  have p₁ : Pivot (adj 2) path (vertex 134) (vertex 214) (vertex 210) first :=
    ⟨by decide +kernel, by decide +kernel, path.take 70, path.drop 72, by decide +kernel, by decide +kernel⟩
  have p₂ : Pivot (adj 2) first.reverse (vertex 0) (vertex 1) (vertex 2) second.reverse :=
    ⟨by decide +kernel, by decide +kernel, first.reverse.take 154, first.reverse.drop 156, by decide +kernel, by decide +kernel⟩
  have p₃ : Pivot (adj 2) second.reverse (vertex 2) (vertex 177) (vertex 178) third.reverse :=
    ⟨by decide +kernel, by decide +kernel, second.reverse.take 200, second.reverse.drop 202, by decide +kernel, by decide +kernel⟩
  have p₄ : Pivot (adj 2) third.reverse (vertex 178) (vertex 179) (vertex 175) fourth.reverse :=
    ⟨by decide +kernel, by decide +kernel, third.reverse.take 197, third.reverse.drop 199, by decide +kernel, by decide +kernel⟩
  have h₁ : Rotations (adj 2) 1 path first := .right .start p₁.move
  have h₂ : Rotations (adj 2) 2 path second := by simpa using Rotations.left h₁ p₂.move
  have h₃ : Rotations (adj 2) 3 path third := by simpa using Rotations.left h₂ p₃.move
  exact ⟨by simpa using Rotations.left h₃ p₄.move, by decide +kernel, by decide +kernel⟩

end CubicTrap.HaarPentagon.RankFiveWitness
#print axioms CubicTrap.HaarPentagon.RankFiveWitness.four_pivots
