import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace CubicTrap

abbrev V (m : ℕ) := ZMod m × Fin 6

def A : Fin 6 → Fin 6 := ![1,0,4,5,2,3]
def B : Fin 6 → Fin 6 := ![2,3,5,4,1,0]
def C : Fin 6 → Fin 6 := ![5,4,0,1,3,2]
def F : Fin 6 → Fin 6 := ![5,3,2,1,4,0]

def flip {m} (x : V m) : V m := (x.1,A x.2)
def up {m} (x : V m) : V m := (x.1+1,B x.2)
def down {m} (x : V m) : V m := (x.1-1,C x.2)
def neighbours {m} (x : V m) : List (V m) := [flip x, up x, down x]
def adj {m} (x y : V m) : Bool := (neighbours x).contains y
def mirror {m} (x : V m) : V m := (-1-x.1,F x.2)
def atCode (m c : ℕ) : V m := ((c/6 : ℕ), ⟨c%6, Nat.mod_lt _ (by decide)⟩)
def reduce (m : ℕ) (x : V 0) : V m := ((Int.cast (R := ZMod m) (show ℤ from x.1)), x.2)

theorem adj_iff {m} {x y : V m} : adj x y = true ↔ y = flip x ∨ y = up x ∨ y = down x := by
  simp [adj,neighbours]

theorem labels : (∀ i, A (A i) = i) ∧ (∀ i, C (B i) = i) ∧ (∀ i, B (C i) = i) ∧
    (∀ i, F (F i) = i) ∧ (∀ i, F (A i) = A (F i)) ∧
    (∀ i, F (B i) = C (F i)) ∧ (∀ i, F (C i) = B (F i)) := by decide

theorem mirror_sq {m} (x : V m) : mirror (mirror x) = x := by
  apply Prod.ext
  · change -1-(-1-x.1)=x.1
    abel
  · exact labels.2.2.2.1 _

theorem mirror_adj_forward {m} {x y : V m} (h : adj x y = true) :
    adj (mirror x) (mirror y) = true := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl (Prod.ext rfl (labels.2.2.2.2.1 _)))
  · apply adj_iff.mpr; right; right
    exact Prod.ext (by change -1-(x.1+1)=(-1-x.1)-1; abel) (labels.2.2.2.2.2.1 _)
  · apply adj_iff.mpr; right; left
    exact Prod.ext (by change -1-(x.1-1)=(-1-x.1)+1; abel) (labels.2.2.2.2.2.2 _)

theorem mirror_adj {m} (x y : V m) : adj (mirror x) (mirror y) = adj x y := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa [mirror_sq] using mirror_adj_forward h, mirror_adj_forward⟩

theorem adj_symm {m} {x y : V m} (h : adj x y = true) : adj y x = true := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl (Prod.ext rfl (labels.1 _).symm))
  · exact adj_iff.mpr (.inr (.inr (Prod.ext (by simp [up,down]) (labels.2.1 _).symm)))
  · exact adj_iff.mpr (.inr (.inl (Prod.ext (by simp [up,down]) (labels.2.2.1 _).symm)))

theorem cubic_simple {m} (x : V m) :
    (neighbours x).length = 3 ∧ (neighbours x).Nodup ∧ x ∉ neighbours x := by
  have hh : ∀ i : Fin 6, [A i,B i,C i].Nodup ∧ i ∉ [A i,B i,C i] := by decide
  have h := hh x.2
  simp [neighbours,flip,up,down,List.nodup_cons,Prod.mk.injEq] at h ⊢
  aesop

end CubicTrap
