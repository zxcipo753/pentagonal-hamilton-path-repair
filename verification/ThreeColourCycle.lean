import HaarFamily

namespace CubicTrap.HaarPentagon

/-- For three different shifts, the repeated colour word i,j,k,i,j,k
traces a simple hexagon. Its six blocks suffice for the local two-exit
condition, even on arbitrarily large quotients. -/
theorem three_colour_hexagon {p : ℕ} (r : ZMod p) (ord : orderOf r=5)
    {i j k : Fin 5} (ij : i≠j) (jk : j≠k) (ik : i≠k) :
    ∃ A B C D E F : Block p, [A,B,C,D,E,F].Nodup ∧
      cross r A i=B ∧ cross r B j=C ∧ cross r C k=D ∧
      cross r D i=E ∧ cross r E j=F ∧ cross r F k=A := by
  let a := port r i
  let b := port r j
  let c := port r k
  have ab : a≠b := fun h => ij (port_inj r ord h)
  have bc : b≠c := fun h => jk (port_inj r ord h)
  have ac : a≠c := fun h => ik (port_inj r ord h)
  have z1 : 0≠a-b := (sub_ne_zero.mpr ab).symm
  have z2 : 0≠c-b := (sub_ne_zero.mpr bc.symm).symm
  have zz : a-b≠c-b := fun h => ac (sub_left_inj.mp h)
  have west : a≠a-b+c := by intro h; apply bc; linear_combination h
  have east : a-b+c≠c := by intro h; apply ab; linear_combination h
  refine ⟨(false,0),(true,a),(false,a-b),(true,a-b+c),(false,c-b),(true,c),?_,?_,?_,?_,?_,?_,?_⟩
  · simp [z1,z2,zz,west,east,ac]
  all_goals simp [cross,←show port r i=a from rfl,←show port r j=b from rfl,
    ←show port r k=c from rfl,a,b,c] <;> ring

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.three_colour_hexagon
