import PentagonRigidity
import FrontFactor

namespace CubicTrap.PentagonFactor
open private CubicTrap.Alternating.third from FrontFactor

/-- An ordinary finite cubic graph with a spanning factor of induced pentagons
gives a frame. The third neighbour and perfect matching are constructed. -/
noncomputable def Frame.ofInducedPentagons {α ι : Type} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (f : ι × Fin 5 ≃ α)
    (cubic : ∀ x, G.degree x = 3)
    (pent : ∀ i (j t : Fin 5), G.Adj (f (i,j)) (f (i,t)) ↔ t=j+1 ∨ j=t+1) :
    Frame α ι (fun x y => decide (G.Adj x y)) := by
  let B (x : α) := (f.symm x).1
  let J (x : α) := (f.symm x).2
  let U (x : α) := f (B x,J x+1)
  let D (x : α) := f (B x,J x-1)
  have rim {x y : α} (h : B x = B y) : G.Adj x y ↔ J y=J x+1 ∨ J x=J y+1 := by
    obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective x
    obtain ⟨⟨k,t⟩,rfl⟩ := f.surjective y
    simp only [B,Equiv.symm_apply_apply] at h
    subst k
    simpa only [J,Equiv.symm_apply_apply] using pent i j t
  have up (x : α) : f.symm (U x) = (B x,J x+1) := Equiv.symm_apply_apply ..
  have down (x : α) : f.symm (D x) = (B x,J x-1) := Equiv.symm_apply_apply ..
  have ue (x : α) : G.Adj x (U x) :=
    (rim (congrArg Prod.fst (up x)).symm).mpr (Or.inl (congrArg Prod.snd (up x)))
  have de (x : α) : G.Adj x (D x) := by
    apply (rim (congrArg Prod.fst (down x)).symm).mpr
    exact Or.inr (by change J x = (f.symm (D x)).2+1; rw [down]; simp)
  have sep (x : α) : U x ≠ D x := fun h =>
    (show ∀ j : Fin 5, j+1≠j-1 by decide) _ (congrArg Prod.snd (f.injective h))
  have either {x y : α} (b : B x = B y) (r : J y=J x+1 ∨ J x=J y+1) : y=U x ∨ y=D x := by
    rcases r with yes|yes
    · apply Or.inl
      apply f.symm.injective
      rw [up]
      exact Prod.ext b.symm yes
    · apply Or.inr
      apply f.symm.injective
      rw [down]
      exact Prod.ext b.symm (eq_sub_of_add_eq yes.symm)
  have ex (x : α) := CubicTrap.Alternating.third G x (U x) (D x) (cubic x) (ue x) (de x) (sep x)
  let M (x : α) := Classical.choose (ex x).exists
  have good (x : α) : G.Adj x (M x) ∧ M x ≠ U x ∧ M x ≠ D x := Classical.choose_spec (ex x).exists
  have outside (x : α) : B (M x) ≠ B x := by
    intro h
    exact (either h.symm ((rim h.symm).mp (good x).1)).elim (good x).2.1 (good x).2.2
  have unique (x y : α) (adj : G.Adj x y) (a : y ≠ U x) (b : y ≠ D x) : y = M x :=
    (ex x).unique ⟨adj,a,b⟩ (good x)
  refine ⟨f.symm,M,?_,outside,?_⟩
  · intro x
    symm
    apply unique (M x) x (good x).1.symm
    · intro h
      apply (outside x).symm
      calc
        B x = B (U (M x)) := congrArg B h
        _ = B (M x) := by simp [B,U]
    · intro h
      apply (outside x).symm
      calc
        B x = B (D (M x)) := congrArg B h
        _ = B (M x) := by simp [B,D]
  · intro x y
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      by_cases eqv : B x=B y
      · exact Or.inr ⟨eqv,(rim eqv).mp h⟩
      · apply Or.inl
        apply unique x y h
        · rintro rfl; exact eqv (congrArg Prod.fst (up x)).symm
        · rintro rfl; exact eqv (congrArg Prod.fst (down x)).symm
    · rintro (rfl|⟨b,r⟩)
      · exact (good x).1
      · exact (rim b).mpr r

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.Frame.ofInducedPentagons
