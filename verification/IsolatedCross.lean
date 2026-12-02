import HaarStatic

namespace CubicTrap.HaarPentagon.Isolated
open Alternating
variable {p : ℕ} {r : ZMod p} {P : List (Vertex p)}

def portUsed (r : ZMod p) (P : List (Vertex p)) (b : Block p) (c : Fin 5) :=
  Uses P (b,c) (mate r (b,c))

theorem used_across (b : Block p) (c : Fin 5) :
    portUsed r P b c ↔ portUsed r P (cross r b c) c := by
  change Uses P (b,c) (cross r b c,c) ↔ Uses P (cross r b c,c) (cross r (cross r b c) c,c)
  rw [cross_invol]
  exact ⟨uses_symm, uses_symm⟩

private theorem colour_inj (ord : orderOf r=5) (b : Block p) : Function.Injective (cross r b) := by
  intro i j heq
  exact congrArg Prod.snd ((simple_ports r ord) (b,i) (b,j) rfl heq)

private theorem mates_ne (ord : orderOf r=5) {A B : Block p} {k i : Fin 5}
    (ab : cross r A k=B) (distinct : i≠k) : cross r B i≠A := by
  have rev : cross r B k=A := by rw [←ab,cross_invol]
  exact fun h => distinct (colour_inj ord B (h.trans rev.symm))

theorem unique_isolated_edge {A B D : Block p} {k : Fin 5}
    (ab : cross r A k=B)
    (exceptional : ∀ X, portUsed r P X k → X=A ∨ X=B ∨ X=D) :
    ∀ X, portUsed r P X k → X=A ∨ X=B := by
  intro X used
  by_cases xa : X=A
  · exact .inl xa
  by_cases xb : X=B
  · exact .inr xb
  have xd := ((exceptional X used).resolve_left xa).resolve_left xb
  have rev : cross r B k=A := by rw [←ab,cross_invol]
  have inj : Function.Injective (fun v : Block p => cross r v k) := fun u v eqv => by
    simpa only [cross_invol] using congrArg (fun z => cross r z k) eqv
  rcases exceptional _ ((used_across X k).mp used) with eqv|eqv|eqv
  · exact (xb (inj (eqv.trans rev.symm))).elim
  · exact (xa (inj (eqv.trans ab.symm))).elim
  · exact (cross_ne r X k (eqv.trans xd.symm)).elim

/-- Of the two ordinary colours at least one is present at B: if both were
absent, both matching neighbours would have to equal the third exception D. -/
theorem opposite_has_colour (ord : orderOf r=5) {A B D : Block p} {i j k : Fin 5}
    (ab : cross r A k=B) (ik : i≠k) (jk : j≠k) (ij : i≠j)
    (ordinary : ∀ X, X≠A → X≠B → X≠D → portUsed r P X i ∧ portUsed r P X j) :
    portUsed r P B i ∨ portUsed r P B j := by
  classical
  by_contra! bad
  have xi : cross r B i=D := by
    by_contra ne
    exact bad.1 ((used_across B i).mpr ((ordinary _ (mates_ne ord ab ik) (cross_ne r B i) ne).1))
  have xj : cross r B j=D := by
    by_contra ne
    exact bad.2 ((used_across B j).mpr ((ordinary _ (mates_ne ord ab jk) (cross_ne r B j) ne).2))
  exact ij (colour_inj ord B (xi.trans xj.symm))

/-- With only A and B exceptional, all ordinary matching colours must also
be used in A, because the only A--B edge has colour k. -/
theorem hole_has_both (ord : orderOf r=5) {A B : Block p} {i j k : Fin 5}
    (ab : cross r A k=B) (ik : i≠k) (jk : j≠k)
    (ordinary : ∀ X, X≠A → X≠B → portUsed r P X i ∧ portUsed r P X j) :
    portUsed r P A i ∧ portUsed r P A j := by
  have toB {c} (ck : c≠k) : cross r A c≠B :=
    fun eqv => ck (colour_inj ord A (eqv.trans ab.symm))
  exact ⟨(used_across A i).mpr (ordinary _ (cross_ne r A i) (toB ik)).1,
    (used_across A j).mpr (ordinary _ (cross_ne r A j) (toB jk)).2⟩

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.unique_isolated_edge
#print axioms CubicTrap.HaarPentagon.Isolated.opposite_has_colour
#print axioms CubicTrap.HaarPentagon.Isolated.hole_has_both
