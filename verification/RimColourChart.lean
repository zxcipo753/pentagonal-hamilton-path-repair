import PrimeHexagonOverlap

namespace CubicTrap.HaarPentagon
open PentagonFactor PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {p : Nat}

/-- Unoriented adjacency in the physical cyclic order of five matching colours. -/
def nextColour (x y : Fin 5) : Prop := x=y+1 ∨ y=x+1

private theorem rim_five_inverts (f : Fin 5 → Fin 5) (inj : Function.Injective f)
    (step : ∀j,nextColour (f j) (f (j+1))) (a b : Fin 5) :
    nextColour (f a) (f b) ↔ nextColour a b := by
  have sym (x y : Fin 5) : nextColour x y → nextColour y x := Or.symm
  constructor
  · intro h
    have before : nextColour (f (b-1)) (f b) := by simpa using step (b-1)
    have after := sym _ _ (step b)
    have diff : f (b-1)≠f (b+1) := fun eqv=>(by decide : ∀j : Fin 5,j-1≠j+1) b (inj eqv)
    have two : ∀ x a u v : Fin 5,nextColour a x → nextColour u x → nextColour v x →
        u≠v → a=u ∨ a=v := by unfold nextColour; decide
    rcases two _ _ _ _ h before after diff with s|s
    · exact .inr (by rw [inj s];simp)
    · exact .inl (inj s)
  · rintro (left|right)
    · rw [left];exact sym _ _ (step b)
    · rw [right];exact step a

/-- A single rotation or reflection of the matching-colour coordinate
puts the shield port at 2, its opposite indexed port at 3 and the
hole partner at 0. The same coordinate preserves all rim adjacencies. -/
theorem rim_colour_chart (r : ZMod p) (H : Rim (adj r) (mate r)) {i : Fin 5}
    (far : i=2 ∨ i=3) :
    ∃l : Fin 5 ≃ Fin 5, (∀x y,nextColour (l x) (l y) ↔ nextColour x y) ∧
      (∀j,l (H.f j).2=if i=2 then j else -j) ∧
      l (H.f 0).2=0 ∧ l (H.f i).2=2 ∧ l (H.f (-i)).2=3 ∧
      ((l (H.f 1).2=1 ∧ l (H.f 4).2=4) ∨ (l (H.f 1).2=4 ∧ l (H.f 4).2=1)) := by
  let f (j : Fin 5) := (H.f j).2
  have blocks (j : Fin 5) : (H.f j).1=(H.f 0).1 := CubicTrap.PentagonFactor.rim_blocks (frame r) H j
  have inject : Function.Injective f := fun a b eqv=>H.f.injective (Prod.ext ((blocks a).trans (blocks b).symm) eqv)
  have step (j : Fin 5) : nextColour (f j) (f (j+1)) := by
    have E := (H.adj j _).mpr (Or.inr (Or.inl (rfl : H.f (j+1)=_)))
    have same := ((graph_adj r _ _).mp E).resolve_left (fun eqv=>H.external j _ eqv.symm)
    exact same.2.symm
  let u : Fin 5 ≃ Fin 5 := Equiv.ofBijective f ⟨inject,Finite.surjective_of_injective inject⟩
  let n : Fin 5 ≃ Fin 5 := ⟨(fun j=> -j),(fun j=> -j),neg_neg,neg_neg⟩
  let orient := if i=2 then Equiv.refl (Fin 5) else n
  let l := u.symm.trans orient
  have map (j) : l (H.f j).2=if i=2 then j else -j := by
    change orient (u.symm (u j))=_
    rw [u.symm_apply_apply]
    by_cases hi : i=2 <;> simp [orient,hi,n]
  have prev (x y) : nextColour (orient x) (orient y) ↔ nextColour x y := by
    by_cases hi : i=2
    · simp [orient,hi]
    · simpa [orient,hi,n] using (by unfold nextColour;decide : ∀a b : Fin 5,nextColour (-a) (-b) ↔ nextColour a b) x y
  refine ⟨l,?_,map,?_⟩
  · intro x y
    change nextColour (orient (u.symm x)) (orient (u.symm y)) ↔ _
    rw [prev]
    have eqv := (rim_five_inverts f inject step (u.symm x) (u.symm y)).symm
    change nextColour (u.symm x) (u.symm y) ↔ nextColour (u (u.symm x)) (u (u.symm y)) at eqv
    simpa using eqv
  · rcases far with rfl|rfl <;> simp only [map] <;> decide

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.rim_colour_chart
