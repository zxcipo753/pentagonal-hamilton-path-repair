import LadderLocal
import LadderDegree
import ExchangeAfter

namespace CubicTrap.Alternating
open Posa PosaExchange SharpRepair
open private CubicTrap.Alternating.join_edges from ExchangeAfter

private theorem edge_in_word {α : Type} (l : List α) (k y : α) (r : List α) :
    Uses (l ++ k::y::r) k y := by
  induction l with
  | nil => exact Multiset.mem_add.mpr (.inl (by simp))
  | cons a l ih =>
    cases l with
    | nil => exact Multiset.mem_add.mpr (.inr ih)
    | cons b l => exact Multiset.mem_add.mpr (.inr ih)

private theorem turn_right_to {α : Type} {p : List α} {z y a b : α} {e : α → α → Bool}
    (nd : p.Nodup) (endz : p.getLast? = some z) (sep : a ≠ b)
    (ha : Uses p y a) (hb : Uses p y b) (ea : e z a = true) (eb : e z b = true) :
    ∃ q k, (k = a ∨ k = b) ∧ q ∈ rightMoves e p ∧ q.getLast? = some y ∧
      edges p + {s(k,z)} = edges q + {s(k,y)} := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem (uses_mem ha)
  rcases List.eq_nil_or_concat l with rfl|⟨l,k,rfl⟩
  · exact ((not_end_of_two nd sep ha hb).1 rfl).elim
  simp only [List.concat_eq_append,List.append_assoc,List.singleton_append] at *
  have hk := neighbors_of_two nd sep ha hb (uses_symm (edge_in_word l k y r))
  have ek : e z k = true := hk.elim (fun h => h ▸ ea) (fun h => h ▸ eb)
  have hend : (y::r).getLast? = some z := by simpa using endz
  let q := l ++ k :: (y::r).reverse
  refine ⟨q,k,hk,?_,?_,?_⟩
  · rw [rightMoves,endz]
    exact turnsFrom_iff.mpr ⟨l,k,y::r,rfl,ek,rfl⟩
  · dsimp [q]; rw [List.reverse_cons]
    simpa only [List.append_assoc,List.cons_append] using
      (List.getLast?_append_of_ne_nil (l ++ k::r.reverse) (show [y] ≠ [] by simp))
  · have hl : (l ++ [k]).getLast? = some k := by simp
    have eq₁ := CubicTrap.Alternating.join_edges hl (show (y::r).head? = some y from rfl)
    have eq₂ := CubicTrap.Alternating.join_edges hl (show (y::r).reverse.head? = some z by rw [List.head?_reverse]; exact hend)
    simp only [List.append_assoc,List.singleton_append,reverse_edges] at eq₁ eq₂
    dsimp only [q]; rw [eq₁,eq₂]; abel

/-- If z can rotate at both path neighbours of y, one of these rotations
exposes y. The multiset identity records precisely the cut and the new join. -/
theorem front_pivot {α : Type} {p : List α} {z y a b : α} {e : α → α → Bool}
    (nd : p.Nodup) (endz : IsEnd p z) (sep : a ≠ b) (ha : Uses p y a)
    (hb : Uses p y b) (ea : e z a = true) (eb : e z b = true) :
    ∃ q k, (k = a ∨ k = b) ∧ Rotations e 1 p q ∧ IsEnd q y ∧
      edges p + {s(k,z)} = edges q + {s(k,y)} := by
  rcases endz with hz|hz
  · obtain ⟨q,k,hk,hq,hy,he⟩ := turn_right_to (e := e) (p := p.reverse)
      (List.nodup_reverse.mpr nd) (by simpa using hz) sep
      (by simpa only [Uses,reverse_edges] using ha)
      (by simpa only [Uses,reverse_edges] using hb) ea eb
    exact ⟨q.reverse,k,hk,Rotations.left .start hq,.inl (by simpa using hy),
      by simpa only [reverse_edges] using he⟩
  · obtain ⟨q,k,hk,hq,hy,he⟩ := turn_right_to nd hz sep ha hb ea eb
    exact ⟨q,k,hk,Rotations.right .start hq,.inr hy,he⟩

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.front_pivot
