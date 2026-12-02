import HaarFamily
namespace CubicTrap.HaarPentagon
variable {p : ℕ} [Fact p.Prime]

private theorem port_add' (r : ZMod p) (ord : orderOf r=5) (a b : Fin 5) :
    port r (a+b)=port r a*port r b := by
  change r^((a.val+b.val)%5)=r^a.val*r^b.val
  rw [←pow_add]
  simpa only [ord] using pow_mod_orderOf r (a.val+b.val)

private def tag (y : ZMod p) (d : Fin 5) : ZMod p := ![0,1,y,-y,-1] d

private theorem tag_injective {y : ZMod p} (yn : y≠0) (yp : y≠1) (ym : y≠-1)
    (two : (2:ZMod p)≠0) : Function.Injective (tag y) := by
  have sign {v : ZMod p} (nz : v≠0) : v≠-v := by
    intro h
    exact nz ((mul_eq_zero.mp (show (2:ZMod p)*v=0 by linear_combination h)).resolve_left two)
  have a := sign (v:=1) one_ne_zero
  have b := sign yn
  have c : (1:ZMod p)≠-y := by intro h; exact ym (by linear_combination h)
  have d : -y≠-(1:ZMod p) := fun h => yp (neg_injective h)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [tag,ne_comm] <;> first | exact (sign yn) h.symm | exact (sign one_ne_zero) h.symm

private theorem fifth_tags (r : ZMod p) (ord : orderOf r=5) :
    ∀d, (port r d-1)^5=(r-1)^5*tag ((1+r)^5) d := by
  have h5 : r^5=1 := ord ▸ pow_orderOf_eq_one r
  have back {u v : ZMod p} (uv : u*v=1) (unit : v^5=1) : (u-1)^5=-(v-1)^5 := by
    calc (u-1)^5 = ((u-1)*v)^5 := by rw [mul_pow,unit,mul_one]
         _ = (-(v-1))^5 := by rw [sub_mul,uv,one_mul,neg_sub]
         _ = -(v-1)^5 := by ring
  have pair : (r^2-1)^5=(r-1)^5*(1+r)^5 := by ring
  intro d
  fin_cases d <;> simp [port,tag]
  · exact pair
  · rw [back (u:=r^3) (v:=r^2) (by linear_combination h5)
      (by rw [←pow_mul, Nat.mul_comm, pow_mul,h5,one_pow]),pair,neg_mul_eq_mul_neg]
  · exact back (u:=r^4) (v:=r) (by linear_combination h5) h5

/-- For a prime other than eleven the five powers of a primitive fifth
root have unique ordered nonzero differences. -/
theorem prime_five_sidon (r : ZMod p) (ord : orderOf r=5) (except : p≠11)
    {a b c d : Fin 5} (cd : c≠d)
    (collision : port r b-port r a=port r d-port r c) : a=c ∧ b=d := by
  have h5 : r^5=1 := ord ▸ pow_orderOf_eq_one r
  have rn : r≠0 := by rintro rfl; norm_num at h5
  have r1 : r≠1 := by rintro rfl; norm_num at ord
  have two : (2:ZMod p)≠0 := by
    intro zero
    have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp zero
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dv with h|h
    · exact Fact.out (p:=p.Prime) |>.ne_one h
    have ordD := ZMod.orderOf_dvd_card_sub_one rn
    rw [ord,h] at ordD
    norm_num at ordD
  have eleven : (11:ZMod p)≠0 := by
    intro zero
    have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd 11 p).mp zero
    exact ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp dv).elim (Fact.out (p:=p.Prime)).ne_one except
  have phi : r^4+r^3+r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r-1)*(r^4+r^3+r^2+r+1)=0 by linear_combination h5)).resolve_left
    exact sub_ne_zero.mpr r1
  let y := (1+r)^5
  have yt : y= -3+5*(r^2+r^3) := by dsimp [y]; linear_combination h5 + 5*phi
  have qt : (r^2+r^3)^2+(r^2+r^3)-1=0 := by linear_combination (r+2)*h5 + phi
  have eqy : y^2+11*y-1=0 := by rw [yt]; linear_combination 25*qt
  have yn : y≠0 := by intro h; rw [h] at eqy; norm_num at eqy
  have yp : y≠1 := by intro h; rw [h] at eqy; exact eleven (by linear_combination eqy)
  have ym : y≠-1 := by intro h; rw [h] at eqy; exact eleven (by linear_combination -eqy)
  have diff (a b : Fin 5) : port r b-port r a=port r a*(port r (b-a)-1) := by
    rw [mul_sub,←port_add' r ord]; simp
  have root (u : Fin 5) : (port r u)^5=1 := by
    rw [port,←pow_mul,Nat.mul_comm,pow_mul,h5,one_pow]
  rw [diff a b,diff c d] at collision
  have sq := congrArg (·^5) collision
  simp only [mul_pow,root,one_mul,fifth_tags r ord] at sq
  have ex := tag_injective yn yp ym two (mul_left_cancel₀ (pow_ne_zero 5 (sub_ne_zero.mpr r1)) sq)
  rw [ex] at collision
  have dc : port r (d-c)-1≠0 := by
    intro zero
    have dc0 := port_inj r ord (show port r (d-c)=port r 0 by simpa [port] using sub_eq_zero.mp zero)
    exact cd ((sub_eq_zero.mp dc0).symm)
  have ac := port_inj r ord (mul_right_cancel₀ dc collision)
  refine ⟨ac,?_⟩
  rw [ac] at ex
  exact sub_left_inj.mp ex

/-- A nonbacktracking closed four-colour word in this prime Haar quotient
forces the exceptional prime. -/
theorem square_forces_eleven (r : ZMod p) (ord : orderOf r=5) (start : Block p)
    (a b c d : Fin 5) (bc : b≠c) (cd : c≠d)
    (closed : cross r (cross r (cross r (cross r start a) b) c) d=start) : p=11 := by
  by_contra except
  have diff : port r b-port r a=port r c-port r d := by
    rcases start with ⟨s,x⟩
    cases s <;> simp [cross] at closed
    · linear_combination -closed
    · linear_combination closed
  exact bc (prime_five_sidon r ord except (Ne.symm cd) diff).2

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_five_sidon
#print axioms CubicTrap.HaarPentagon.square_forces_eleven
