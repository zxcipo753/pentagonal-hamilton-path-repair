import LadderCompletion

namespace CubicTrap.Alternating
open Posa SharpRepair

/-- Hole x, its twin y across a square, the common neighbours a,b, the
matching neighbours c,d of x,y, and the next two common neighbours u,v.
The eight entries have indices 0,1,2,3,4,5,6,7 in this order. -/
structure SquarePatch {α : Type} (e : α → α → Bool) (f : Fin 8 ↪ α) : Prop where
  sym : ∀ x y, e x y = true → e y x = true
  near : ∀ i ∈ ([2,3,4] : List (Fin 8)), e (f 0) (f i) = true
  pivot : e (f 5) (f 1) = true
  twin : ∀ i ∈ ([2,3] : List (Fin 8)), ∃ w, ∀ z, e (f i) z = true → z=f 0 ∨ z=f 1 ∨ z=w
  left : ∀ z, e (f 4) z = true → z=f 0 ∨ z=f 6 ∨ z=f 7
  right : ∀ z, e (f 5) z = true → z=f 1 ∨ z=f 6 ∨ z=f 7

private theorem constAlong {α : Type} {S : α → Prop} {p : List α}
    (eqS : ∀ x y, Uses p x y → (S x ↔ S y)) :
    ∀ x ∈ p, ∀ y ∈ p, S x ↔ S y := by
  induction p with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      have ab := eqS a b (show Uses (a::b::t) a b from Multiset.mem_add.mpr (.inl (by simp)))
      have tail := ih (fun x y h => eqS x y (Multiset.mem_add.mpr (.inr h)))
      have fromHead (x) (hx : x ∈ a::b::t) : S a ↔ S x := by
        rcases List.mem_cons.mp hx with hx|hx
        · rw [hx]
        · exact ab.trans (tail b (.head _) _ hx)
      intro x hx y hy
      exact (fromHead x hx).symm.trans (fromHead y hy)

/-- This local neighbourhood makes every path missing f 0 extensible in at most one rotation. -/
theorem square_patch_completion {α : Type} {e : α → α → Bool} {f : Fin 8 ↪ α}
    (g : SquarePatch e f) (p : List α) (nd : p.Nodup)
    (hp : p.Chain' (fun x y => e x y = true)) (supp : ∀ x, x ∈ p ↔ x ≠ f 0) :
    ∃ q n, n ≤ 1 ∧ Rotations e n p q ∧
      (HamiltonOrdering e (f 0 :: q) ∨ HamiltonOrdering e (q ++ [f 0])) := by
  classical
  have done {q n z} (hn : n ≤ 1) (rot : Rotations e n p q) (endz : IsEnd q z)
      (edge : e (f 0) z = true) : ∃ q n, n ≤ 1 ∧ Rotations e n p q ∧
        (HamiltonOrdering e (f 0 :: q) ∨ HamiltonOrdering e (q ++ [f 0])) := by
    have perm := reach_perm rot.reach
    exact ⟨q,n,hn,rot,complete_at_end g.sym (perm.nodup_iff.mpr nd)
      (PosaExchange.reach_path g.sym hp rot.reach) (fun x => perm.mem_iff.trans (supp x)) endz edge⟩
  by_cases direct : ∃ z, IsEnd p z ∧ e (f 0) z = true
  · obtain ⟨z,he,ha⟩ := direct; exact done (n := 0) (by decide) .start he ha
  have interior {i} (hi : i ∈ ([2,3,4] : List (Fin 8))) : ¬ IsEnd p (f i) :=
    fun h => direct ⟨_,h,g.near _ hi⟩
  have distinct {i j : Fin 8} (h : i ≠ j) : f i ≠ f j := fun he => h (f.injective he)
  have at' {i : Fin 8} (h : i ≠ 0) : f i ∈ p := (supp _).mpr (distinct h)
  have force {i : Fin 8} {u v : α} (hi : i ≠ 0) (he : ¬IsEnd p (f i))
      (choices : ∀ z, Uses p (f i) z → z=u ∨ z=v) : Uses p (f i) u ∧ Uses p (f i) v := by
    obtain ⟨l,r,ne,hl,hr⟩ := interior_two nd (at' hi) (fun h => he (.inl h)) (fun h => he (.inr h))
    rcases choices _ hl with rfl|rfl <;> rcases choices _ hr with h|h <;> subst_vars <;> tauto
  have nohole {x z} (h : Uses p x z) : z ≠ f 0 := (supp z).mp (uses_mem_right h)
  have twin {i : Fin 8} (hi : i ∈ ([2,3] : List (Fin 8))) : Uses p (f i) (f 1) := by
    obtain ⟨w,hw⟩ := g.twin i hi
    have hh : i=2 ∨ i=3 := by simpa using hi
    apply (force (u := f 1) (v := w) (by rcases hh with rfl|rfl <;> decide)
      (interior (by rcases hh with rfl|rfl <;> decide)) ?_).1
    intro z hz
    exact (hw z (uses_legal g.sym hp hz)).resolve_left (nohole hz)
  have pinned {z} (h : Uses p (f 1) z) : z=f 2 ∨ z=f 3 :=
    neighbors_of_two nd (distinct (by decide)) (uses_symm (twin (by decide))) (uses_symm (twin (by decide))) h
  have c := force (i := 4) (u := f 6) (v := f 7) (by decide) (interior (by decide))
    (fun z hz => (g.left z (uses_legal g.sym hp hz)).resolve_left (nohole hz))
  by_cases d : IsEnd p (f 5)
  · obtain ⟨q,z,rot,endz,hz⟩ := pivot_end_neighbor d (at' (i := 1) (by decide)) (distinct (by decide)) g.pivot
    rcases pinned hz with rfl|rfl <;> exact done (by decide) rot endz (g.near _ (by decide))
  have other := force (i := 5) (u := f 6) (v := f 7) (by decide) d (by
    intro z hz
    refine (g.right z (uses_legal g.sym hp hz)).resolve_left ?_
    intro h; subst z
    rcases pinned (uses_symm hz) with he|he <;> exact distinct (by decide) he)
  let S (x : α) := x=f 4 ∨ x=f 5 ∨ x=f 6 ∨ x=f 7
  have closed {x y} (h : Uses p x y) (hs : S x) : S y := by
    rcases hs with h'|h'|h'|h' <;> subst x
    · exact (neighbors_of_two nd (distinct (by decide)) c.1 c.2 h).elim
        (fun he => Or.inr (.inr (.inl he))) (fun he => Or.inr (.inr (.inr he)))
    · exact (neighbors_of_two nd (distinct (by decide)) other.1 other.2 h).elim
        (fun he => Or.inr (.inr (.inl he))) (fun he => Or.inr (.inr (.inr he)))
    · exact (neighbors_of_two nd (distinct (by decide)) (uses_symm c.1) (uses_symm other.1) h).elim
        Or.inl (fun he => Or.inr (.inl he))
    · exact (neighbors_of_two nd (distinct (by decide)) (uses_symm c.2) (uses_symm other.2) h).elim
        Or.inl (fun he => Or.inr (.inl he))
  have inside : S (f 1) := (constAlong (p := p) (S := S)
    (fun x y h => ⟨closed h,closed (uses_symm h)⟩) (f 4) (at' (by decide)) (f 1) (at' (by decide))).mp (.inl rfl)
  rcases inside with hh|hh|hh|hh <;> exact False.elim (distinct (by decide) hh)

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.square_patch_completion
