import FrontCount
import ExchangeAfter

namespace CubicTrap.Alternating
open Posa PosaExchange SharpRepair
open private CubicTrap.Alternating.join_edges from ExchangeAfter
open private CubicTrap.Alternating.pair_mem from LadderLocal

private theorem pivot_balance_right {α : Type} {p : List α} {z x : α} {e : α → α → Bool}
    (endz : p.getLast? = some z) (onPath : x ∈ p) (sep : x ≠ z) (edge : e z x = true) :
    ∃ q y, q ∈ rightMoves e p ∧ Uses p x y ∧
      edges p + {s(x,z)} = edges q + {s(x,y)} := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem onPath
  cases r with
  | nil => simp at endz; exact (sep endz).elim
  | cons y r =>
    have hend : (y::r).getLast? = some z := by simpa using endz
    refine ⟨l ++ x :: (y::r).reverse,y,?_,CubicTrap.Alternating.pair_mem l x y r,?_⟩
    · rw [rightMoves,endz]
      exact turnsFrom_iff.mpr ⟨l,x,y::r,rfl,edge,rfl⟩
    · have hl : (l ++ [x]).getLast? = some x := by simp
      have eq₁ := CubicTrap.Alternating.join_edges hl (show (y::r).head? = some y from rfl)
      have eq₂ := CubicTrap.Alternating.join_edges hl (show (y::r).reverse.head? = some z by rw [List.head?_reverse]; exact hend)
      simp only [List.append_assoc,List.singleton_append,reverse_edges] at eq₁ eq₂
      rw [eq₁,eq₂]; abel

theorem pivot_balance {α : Type} {p : List α} {z x : α} {e : α → α → Bool}
    (hend : IsEnd p z) (onPath : x ∈ p) (sep : x ≠ z) (edge : e z x = true) :
    ∃ q y, Rotations e 1 p q ∧ Uses p x y ∧
      edges p + {s(x,z)} = edges q + {s(x,y)} := by
  rcases hend with h|h
  · obtain ⟨q,y,hr,hy,bal⟩ := pivot_balance_right (p := p.reverse) (by simpa using h)
      (List.mem_reverse.mpr onPath) sep edge
    exact ⟨q.reverse,y,Rotations.left .start hr,
      by simpa only [Uses,reverse_edges] using hy,by simpa only [reverse_edges] using bal⟩
  · obtain ⟨q,y,hr,hy,bal⟩ := pivot_balance_right h onPath sep edge
    exact ⟨q,y,Rotations.right .start hr,hy,bal⟩

/-- If the endpoint's matching edge is absent, rotating at its mate gains
one matching edge, provided that mate occurs on the path. -/
theorem mate_rotation_gain {α : Type} {p : List α} {z : α} {e : α → α → Bool}
    {mate : α → α} (hend : IsEnd p z) (hm : mate z ∈ p) (hne : mate z ≠ z)
    (hmiss : ¬Uses p z (mate z)) (adjacent : e z (mate z) = true)
    (hinv : Function.Involutive mate) : ∃ q,
      Rotations e 1 p q ∧ matchCount mate q = matchCount mate p + 1 := by
  obtain ⟨q,y,rot,hy,bal⟩ := pivot_balance hend hm hne adjacent
  refine ⟨q,rot,matchCount_gain mate hinv bal (hinv z) ?_⟩
  rw [hinv z]
  intro he; subst y
  exact hmiss (uses_symm hy)

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.mate_rotation_gain
