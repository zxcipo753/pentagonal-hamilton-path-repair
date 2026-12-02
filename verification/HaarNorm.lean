import HaarFamily

namespace CubicTrap.HaarPentagon.ColourNorm
variable {p : Nat} [Fact p.Prime]

/-- Multiplicities of the five possible colours, allowing signed differences. -/
structure Counts where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq

def diff (x y : Counts) : Counts :=
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d,x.e-y.e⟩

def Counts.value (x : Counts) (r : ZMod p) : ZMod p :=
  x.a + x.b*r + x.c*r^2 + x.d*r^3 + x.e*r^4

private def diag (x : Counts) :=
  x.a^2 + x.b^2 + x.c^2 + x.d^2 + x.e^2
private def near (x : Counts) :=
  x.a*x.b+x.b*x.c+x.c*x.d+x.d*x.e+x.e*x.a
private def far (x : Counts) :=
  x.a*x.c+x.b*x.d+x.c*x.e+x.d*x.a+x.e*x.b

def norm (x : Counts) : Int :=
  let A := diag x - far x
  let B := near x - far x
  A^2-A*B-B^2

/-- A zero at a primitive fifth root modulo a prime forces the integral
cyclotomic norm to vanish there. -/
theorem norm_vanish (r : ZMod p) (ord : orderOf r=5) (x : Counts)
    (zero : x.value r=0) : ((norm x : Int) : ZMod p)=0 := by
  have pow5 : r^5=1 := ord ▸ pow_orderOf_eq_one r
  have ne : r≠1 := by rintro rfl; simp at ord
  have phi : 1+r+r^2+r^3+r^4=0 := by
    apply (mul_eq_zero.mp (show (1+r+r^2+r^3+r^4)*(r-1)=0 by linear_combination pow5)).resolve_right
    exact sub_ne_zero.mpr ne
  have p6 : r^6=r := by linear_combination r*pow5
  have p7 : r^7=r^2 := by linear_combination r^2*pow5
  have p8 : r^8=r^3 := by linear_combination r^3*pow5
  let t:=r+r^4
  let s:=r^2+r^3
  have plus : t+s = -1 := by dsimp [t,s]; linear_combination phi
  have times : t*s = -1 := by dsimp [t,s]; linear_combination phi+p6+p7
  let A:ZMod p := ↑(diag x-far x)
  let B:ZMod p := ↑(near x-far x)
  have factor : x.value r * (x.a+x.e*r+x.d*r^2+x.c*r^3+x.b*r^4)= A+B*t := by
    dsimp [Counts.value,A,B,t,diag,near,far]
    push_cast
    ring_nf
    rw [pow5,p6,p7,p8]
    -- The remaining coefficients of 1,r,...,r^4 agree modulo Phi_5.
    linear_combination (x.a*x.c+x.b*x.d+x.c*x.e+x.d*x.a+x.e*x.b : ZMod p)*phi
  have az : A+B*t=0 := by rw [←factor,zero,zero_mul]
  have n : A^2-A*B-B^2=0 := by
    linear_combination (A+B*s)*az - A*B*plus - B^2*times
  simpa only [norm,A,B,Int.cast_sub,Int.cast_pow,Int.cast_mul] using n

end CubicTrap.HaarPentagon.ColourNorm
#print axioms CubicTrap.HaarPentagon.ColourNorm.norm_vanish
