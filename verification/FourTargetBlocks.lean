import FourMateCharge
import HaarHost

namespace CubicTrap.HaarPentagon
variable {p : Nat} [Fact p.Prime]

private theorem four_offsets (t : ZMod p) (nz : t≠0) (sq : t^2≠1) (fifth : t^5=1) :
    [1-t,t^2-t,t^2-t^3,t^4-t^3].Nodup := by
  have f : 1-t≠0 := by
    intro bad
    have y : t=1 := (sub_eq_zero.mp bad).symm
    exact sq (by rw [y]; norm_num)
  have g : 1-t^2≠0 := sub_ne_zero.mpr (Ne.symm sq)
  have j : 1+t^3≠0 := by
    intro bad
    have neg : t^3= -1 := by linear_combination bad
    have sixth : t=t^6 := by calc
      t = t^5*t := by rw [fifth,one_mul]
      _ = t^6 := by ring
    have equ : t=1 := by calc
      t = (t^3)^2 := sixth.trans (by ring)
      _ = 1 := by rw [neg]; norm_num
    exact f (by rw [equ]; ring)
  have a : 1-t≠t^2-t := fun h => g (by linear_combination h)
  have b : 1-t≠t^2-t^3 := fun h => (mul_ne_zero f g) (by linear_combination h)
  have c : 1-t≠t^4-t^3 := fun h => (mul_ne_zero f j) (by linear_combination h)
  have d : t^2-t≠t^2-t^3 := fun h => (mul_ne_zero nz g) (by linear_combination -h)
  have e : t^2-t≠t^4-t^3 := fun h => (mul_ne_zero (mul_ne_zero nz f) g) (by linear_combination -h)
  have n : t^2-t^3≠t^4-t^3 := fun h => (mul_ne_zero (pow_ne_zero 2 nz) g) (by linear_combination h)
  simp [List.nodup_cons, a,b,c,d,e,n]

/-- In both cyclic labellings, the four two-step destinations for a
rim contact with the hole or with the exterior pivot are distinct. -/
theorem four_target_blocks (r : ZMod p) (ord : orderOf r=5) (B : Block p) (i : Fin 5) (rev : Bool) :
    let l := portNumber i rev
    let H := cross r B (l 1)
    let D := cross r B (l 3)
    [cross r H (l 0),cross r H (l 2),cross r D (l 2),cross r D (l 4)].Nodup := by
  let s : Fin 5 := if rev then -1 else 1
  let a := port r i
  let t := port r s
  have rr : r≠0 := by
    intro v
    exact (by decide : (1:Fin 5)≠2) (port_inj r ord (by simp [port,v]))
  have an : a≠0 := pow_ne_zero _ rr
  have tn : t≠0 := pow_ne_zero _ rr
  have idx (k : Fin 5) : portNumber i rev (k+1)=portNumber i rev k+s := by
    cases rev <;> simp [portNumber,s] <;> abel
  have coeff (n : Nat) : port r (portNumber i rev (n:Fin 5))=a*t^n := by
    induction n with
    | zero => simp [portNumber,a]
    | succ n ih => rw [Nat.cast_succ,idx,port_add r ord,ih,pow_succ,mul_assoc]
  have h0 : portNumber i rev 0=i := by cases rev <;> simp [portNumber]
  have diff : portNumber i rev 2≠i := (by decide : ∀i rev, portNumber i rev 2≠i) i rev
  have sq : t^2≠1 := by
    intro eqv
    exact diff (port_inj r ord (by simpa [eqv,a] using coeff 2))
  have fifth : t^5=1 := by
    have mul := coeff 5
    change port r (portNumber i rev 0)=a*t^5 at mul
    rw [h0] at mul
    apply mul_left_cancel₀ an
    simpa only [mul_one] using mul.symm
  obtain ⟨side,x⟩ := B
  have nd := four_offsets t tn sq fifth
  let F (v : ZMod p) : Block p := (side,if side then x+a*v else x-a*v)
  have inj : Function.Injective F := by
    intro v w eqv
    have h := congrArg Prod.snd eqv
    cases side <;> simpa [F,an] using h
  have bound := nd.map inj
  change ([cross r (cross r (side,x) _) _,cross r (cross r (side,x) _) _,
    cross r (cross r (side,x) _) _,cross r (cross r (side,x) _) _] : List (Block p)).Nodup
  convert bound using 1
  simp only [List.map_cons,List.map_nil]
  cases side <;> simp only [cross,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    show port r (portNumber i rev 0)=a*t^0 from coeff 0,
    show port r (portNumber i rev 1)=a*t^1 from coeff 1,
    show port r (portNumber i rev 2)=a*t^2 from coeff 2,
    show port r (portNumber i rev 3)=a*t^3 from coeff 3,
    show port r (portNumber i rev 4)=a*t^4 from coeff 4,F,pow_zero,pow_one,mul_one] <;>
    congr 2 <;> ring

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_target_blocks
