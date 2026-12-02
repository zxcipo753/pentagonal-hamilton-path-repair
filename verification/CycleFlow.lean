import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace CubicTrap.PentagonFactor.CycleFlow

/-- A cyclically ordered edge set of length at least three. Slot j joins j to j+1. -/
abbrev Mask (n : ℕ) := Fin (n+3) → Bool

abbrev last (n : ℕ) : Fin (n+3) := Fin.last (n+2)

def flip {n : ℕ} (x : Mask n) (j : Fin (n+3)) : Mask n := Function.update x j (!x j)

private theorem last_ne_zero (n : ℕ) : last n≠0 := by
  intro h
  have v:=congrArg Fin.val h
  simp [last] at v

private theorem one_away (n : ℕ) : (1 : Fin (n+3))≠0 := by
  intro h
  have v:=congrArg Fin.val h
  norm_num at v

/-- Up to the last vertex, the clockwise arc from an ordinary vertex
preserves both slots incident with the distinguished vertex zero. -/
private theorem ordinary_arc {n : ℕ} (At : Fin (n+3) → Mask n → Prop)
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j))
    (j : Fin (n+3)) (x : Mask n) (away : j≠0) (hx : At j x) :
    ∃z, At (last n) z ∧ z 0=x 0 ∧ z (last n)=x (last n) := by
  by_cases terminal : j=last n
  · exact ⟨x,terminal ▸ hx,rfl,rfl⟩
  · have below : j<Fin.last (n+2) := lt_of_le_of_ne (Fin.le_last _) terminal
    have pos : j+1≠0 := Ne.symm (ne_of_lt (Fin.add_one_pos j below))
    obtain ⟨z,hz,h₀,hL⟩:=ordinary_arc At step (j+1) (flip x j) pos (step j x hx away)
    exact ⟨z,hz,by simpa [flip,Ne.symm away] using h₀,by simpa [flip,Ne.symm terminal] using hL⟩
termination_by n+2-j.val
decreasing_by
  change n+2-(j+1).val < n+2-j.val
  rw [Fin.val_add_one_of_lt below]
  have bound : j.val<n+2 := below
  omega

/-- Short and long arcs to zero have complementary actions on both
incident slots, for every finite cycle of length at least three. -/
theorem two_arc_masks {n : ℕ} (At : Fin (n+3) → Mask n → Prop)
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (x : Mask n) (hx : At 1 x) :
    ∃z u v, At (last n) z ∧ At 0 u ∧ At 0 v ∧ z (last n)=x (last n) ∧
      u 0= !x 0 ∧ u (last n)=x (last n) ∧ v 0=x 0 ∧ v (last n)= !x (last n) := by
  obtain ⟨z,hz,old₀,oldL⟩:=ordinary_arc At (fun j y h off=>(step j y h off).1) 1 x (one_away n) hx
  have short:= (step 1 x hx (one_away n)).2
  have long:= (step (last n) z hz (last_ne_zero n)).1
  have cancel : (1:Fin (n+3))-1=0 := Fin.sub_self
  rw [cancel] at short
  rw [Fin.last_add_one] at long
  exact ⟨z,flip x 0,flip z (last n),hz,short,long,oldL,
    by simp [flip],by simp [flip,last_ne_zero],
    by simpa [flip,Ne.symm (last_ne_zero n)] using old₀,by simp [flip,oldL]⟩

/-- If the final crossings from both neighbours must gain their edge, the
two reachable endpoint masks at zero disagree in opposite directions.
There is no restriction on the signs of any other crossings. -/
theorem opposite_last_arrivals {n : ℕ} (At : Fin (n+3) → Mask n → Prop)
    (step : ∀j x, At j x → j≠0 → At (j+1) (flip x j) ∧ At (j-1) (flip x (j-1)))
    (enter_right : ∀x, At (last n) x → x (last n)=false)
    (enter_left : ∀x, At 1 x → x 0=false) (start : ∃x, At 1 x) :
    ∃u v, At 0 u ∧ At 0 v ∧ u 0=true ∧ u (last n)=false ∧ v 0=false ∧ v (last n)=true := by
  obtain ⟨x,hx⟩:=start
  obtain ⟨z,u,v,hz,hu,hv,zL,u₀,uL,v₀,vL⟩:=two_arc_masks At step x hx
  have unused₀:=enter_left x hx
  have unusedL:=zL.symm.trans (enter_right z hz)
  exact ⟨u,v,hu,hv,by simpa [unused₀] using u₀,uL.trans unusedL,
    v₀.trans unused₀,by simpa [unusedL] using vL⟩

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.opposite_last_arrivals
