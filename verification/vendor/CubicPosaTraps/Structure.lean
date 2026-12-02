import Graph
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Graph structure of the cylindrical six-state family. -/
namespace CubicTrap

def graph (m : ℕ) : SimpleGraph (V m) where
  Adj x y := adj x y = true
  symm _ _ := adj_symm
  loopless x hx := (cubic_simple x).2.2 (by simpa [adj] using hx)

instance (m : ℕ) : DecidableRel (graph m).Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem degree_three (m : ℕ) [NeZero m] (x : V m) : (graph m).degree x = 3 := by
  have h : (graph m).neighborFinset x = (neighbours x).toFinset := by
    ext y
    simp [graph,adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, List.toFinset_card_of_nodup (cubic_simple x).2.1]
  exact (cubic_simple x).1

private theorem rf {m} (x : V m) : (graph m).Reachable x (flip x) :=
  SimpleGraph.Adj.reachable (G := graph m) (adj_iff.mpr (.inl rfl))
private theorem ru {m} (x : V m) : (graph m).Reachable x (up x) :=
  SimpleGraph.Adj.reachable (G := graph m) (adj_iff.mpr (.inr (.inl rfl)))
private theorem rd {m} (x : V m) : (graph m).Reachable x (down x) :=
  SimpleGraph.Adj.reachable (G := graph m) (adj_iff.mpr (.inr (.inr rfl)))

private theorem step_level {m} (x : V m) : (graph m).Reachable x (x.1+1,x.2) := by
  have h := (ru x).trans ((ru _).trans ((ru _).trans ((rf _).trans ((rd _).trans ((rf _).trans (rd _)))) ))
  have hl : ∀ i, C (A (C (A (B (B (B i)))))) = i := by decide
  convert h using 1
  apply Prod.ext
  · change x.1+1 = x.1+1+1+1-1-1
    abel
  · exact (hl _).symm

private theorem within_label {m : ℕ} [NeZero m] (a b : ZMod m) (i : Fin 6) :
    (graph m).Reachable (a,i) (b,i) := by
  have many (k : ℕ) : (graph m).Reachable (a,i) (a+(k:ZMod m),i) := by
    induction k with
    | zero => simpa using (SimpleGraph.Reachable.refl (G := graph m) (a,i))
    | succ k ih => simpa [Nat.cast_succ,add_assoc] using ih.trans (step_level _)
  simpa using many (b-a).val

theorem connected (m : ℕ) [NeZero m] : (graph m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (graph m)).mpr
  refine ⟨(0,0),?_⟩
  let P := fun i : Fin 6 => ∃ z : ZMod m, (graph m).Reachable (0,0) (z,i)
  have a {i} (h : P i) : P (A i) := by
    obtain ⟨z,hz⟩ := h
    exact ⟨z,hz.trans (rf _)⟩
  have b {i} (h : P i) : P (B i) := by
    obtain ⟨z,hz⟩ := h
    exact ⟨z+1,hz.trans (ru _)⟩
  have h0 : P 0 := ⟨0,.rfl⟩
  have hl (i : Fin 6) : P i := by
    fin_cases i
    · exact h0
    · exact a h0
    · exact b h0
    · exact b (a h0)
    · exact a (b h0)
    · exact b (b h0)
  rintro ⟨z,i⟩
  obtain ⟨w,hw⟩ := hl i
  exact hw.trans (within_label _ _ _)

/-- Six commuting-with-the-right-action permutations sending label 0
to the indicated label. They are the left translations of S₃. -/
private def leftTable : Fin 6 → Fin 6 → Fin 6 := ![
  ![0,1,2,3,4,5], ![1,0,3,2,5,4], ![2,4,5,1,3,0],
  ![3,5,4,0,2,1], ![4,2,1,5,0,3], ![5,3,0,4,1,2]]
private def invTable : Fin 6 → Fin 6 := ![0,1,5,3,4,2]

private theorem leftLaws :
    (∀ t, leftTable t 0 = t) ∧
    (∀ t i, leftTable (invTable t) (leftTable t i) = i) ∧
    (∀ t i, leftTable t (leftTable (invTable t) i) = i) ∧
    (∀ t i, leftTable t (A i) = A (leftTable t i)) ∧
    (∀ t i, leftTable t (B i) = B (leftTable t i)) ∧
    (∀ t i, leftTable t (C i) = C (leftTable t i)) := by decide

private def shift {m} (x y : V m) : V m := (x.1+y.1,leftTable x.2 y.2)
private def unshift {m} (x y : V m) : V m := (y.1-x.1,leftTable (invTable x.2) y.2)

private theorem shift_adj {m} (x : V m) {u v : V m} (h : (graph m).Adj u v) :
    (graph m).Adj (shift x u) (shift x v) := by
  rcases adj_iff.mp h with rfl|rfl|rfl
  · exact adj_iff.mpr (.inl (Prod.ext rfl (leftLaws.2.2.2.1 _ _)))
  · exact adj_iff.mpr (.inr (.inl (Prod.ext (by change _+(_+1)=_+_+1; abel)
      (leftLaws.2.2.2.2.1 _ _))))
  · exact adj_iff.mpr (.inr (.inr (Prod.ext (by change _+(_-1)=_+_-1; abel)
      (leftLaws.2.2.2.2.2 _ _))))

private def shiftIso {m} (x : V m) : graph m ≃g graph m where
  toFun := shift x
  invFun := unshift x
  left_inv y := Prod.ext (by simp [shift,unshift]) (leftLaws.2.1 _ _)
  right_inv y := Prod.ext (by simp [shift,unshift]) (leftLaws.2.2.1 _ _)
  map_rel_iff' := by
    intro a b
    refine ⟨fun h => ?_, shift_adj x⟩
    let i : V m := (-x.1,invTable x.2)
    have cancel (y : V m) : shift i (shift x y) = y :=
      Prod.ext (by simp [i,shift]) (leftLaws.2.1 _ _)
    change (graph m).Adj (shift x a) (shift x b) at h
    simpa only [cancel] using shift_adj i h

theorem vertex_transitive (m : ℕ) (x y : V m) :
    ∃ φ : graph m ≃g graph m, φ x = y := by
  have base (z : V m) : shiftIso z (0,0) = z :=
    Prod.ext (by change z.1+0=z.1; simp) (leftLaws.1 _)
  refine ⟨(shiftIso x).symm.trans (shiftIso y),?_⟩
  change shiftIso y ((shiftIso x).symm x) = y
  have hx : (shiftIso x).symm x = (0,0) := by
    nth_rw 2 [←base x]
    exact RelIso.symm_apply_apply _ _
  rw [hx,base]

end CubicTrap
