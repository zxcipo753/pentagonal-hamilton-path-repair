import RotationCount

/-! Rotating an endpoint towards a prescribed neighbour of the pivot. -/
namespace CubicTrap.Alternating
open Posa PosaExchange SharpRepair

variable {α : Type} {e : α → α → Bool}

/-- An endpoint of the indicated ordering. -/
def IsEnd (p : List α) (z : α) : Prop := p.head? = some z ∨ p.getLast? = some z

private theorem pair_mem (l : List α) (x y : α) (r : List α) :
    s(x,y) ∈ edges (l ++ x :: y :: r) := by
  induction l with
  | nil => simp [edges]
  | cons u l ih =>
    cases l with
    | nil => exact Multiset.mem_add.mpr (.inr ih)
    | cons v ls => exact Multiset.mem_add.mpr (.inr ih)

private theorem right_pivot {p : List α} {z x : α}
    (hz : p.getLast? = some z) (hx : x ∈ p) (hne : x ≠ z) (ha : e z x = true) :
    ∃ q y, q ∈ rightMoves e p ∧ q.getLast? = some y ∧ s(x,y) ∈ edges p := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  cases r with
  | nil =>
    simp at hz
    exact (hne hz).elim
  | cons y ys =>
    refine ⟨l ++ x :: (y :: ys).reverse, y, ?_, ?_, pair_mem l x y ys⟩
    · rw [rightMoves,hz]
      exact turnsFrom_iff.mpr ⟨l,x,y :: ys,rfl,ha,rfl⟩
    · rw [List.reverse_cons]
      simpa only [List.append_assoc,List.cons_append] using
        (List.getLast?_append_of_ne_nil (l ++ x :: ys.reverse) (show [y] ≠ [] by simp))

/-- Rotating at x exposes one of its two possible path neighbours. -/
theorem pivot_end_neighbor {p : List α} {z x : α} (hend : IsEnd p z) (hx : x ∈ p)
    (hne : x ≠ z) (hadj : e z x = true) :
    ∃ q y, Rotations e 1 p q ∧ IsEnd q y ∧ s(x,y) ∈ edges p := by
  rcases hend with hz | hz
  · obtain ⟨q,y,hq,hy,he⟩ := right_pivot (p := p.reverse) (by simpa using hz)
      (List.mem_reverse.mpr hx) hne hadj
    exact ⟨q.reverse,y,Rotations.left .start hq,Or.inl (by simpa using hy),by simpa only [reverse_edges] using he⟩
  · obtain ⟨q,y,hq,hy,he⟩ := right_pivot hz hx hne hadj
    exact ⟨q,y,Rotations.right .start hq,Or.inr hy,he⟩

theorem pivot_end_reach {p : List α} {z x : α} {S : α → Prop}
    (hend : IsEnd p z) (hx : x ∈ p) (hne : x ≠ z) (hadj : e z x = true)
    (hset : ∀ y, s(x,y) ∈ edges p → S y) :
    ∃ q y, Reach e p q ∧ IsEnd q y ∧ S y := by
  obtain ⟨q,y,h,h',hy⟩ := pivot_end_neighbor hend hx hne hadj
  exact ⟨q,y,h.reach,h',hset y hy⟩

end CubicTrap.Alternating
