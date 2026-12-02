import HaarNorm
namespace CubicTrap.HaarPentagon.ColourNorm
abbrev Colour := Fin 5

private def weight (i j k t : Colour) : Int :=
  (if i=t then 1 else 0)+(if j=t then 1 else 0)+(if k=t then 1 else 0)

def triple (i j k : Colour) : Counts :=
  ⟨weight i j k 0,weight i j k 1,weight i j k 2,weight i j k 3,weight i j k 4⟩

private def pools : List Counts := do
  let i ← List.finRange 5
  let j ← List.finRange 5
  let k ← List.finRange 5
  guard (i≤j ∧ j≤k)
  return triple i j k

private theorem covered (i j k : Colour) : triple i j k∈pools := by
  have table : (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
      (List.finRange 5).all (fun c => decide (triple a b c∈pools))))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table i (List.mem_finRange _)) j (List.mem_finRange _)) k (List.mem_finRange _))

private def inventory : List Int := [0,5,25,55,80,125,155,205,275,305,405]

set_option maxRecDepth 10000 in
/-- Complete norm inventory for differences of two unordered triples. -/
theorem triple_norm_values :
    pools.all (fun x => pools.all (fun y => inventory.contains (norm (diff x y)))) = true ∧
    inventory.all (fun t => pools.any (fun x => pools.any (fun y => norm (diff x y)==t))) = true :=
  by decide +kernel

private def exceptionProduct : Int := 2*3*5*11*31*41*61

set_option maxRecDepth 12000 in
private theorem norm_table : pools.all (fun x => pools.all (fun y =>
    decide (x=y ∨ norm (diff x y) ∣ exceptionProduct^4)))=true := by decide +kernel

private theorem value_triple {p : Nat} [Fact p.Prime] (r : ZMod p) (i j k : Colour) :
    (triple i j k).value r = port r i+port r j+port r k := by
  have unit (t : Colour) : ((if t=0 then 1 else 0 : Int) : ZMod p) +
      ((if t=1 then 1 else 0 : Int) : ZMod p)*r +
      ((if t=2 then 1 else 0 : Int) : ZMod p)*r^2 +
      ((if t=3 then 1 else 0 : Int) : ZMod p)*r^3 +
      ((if t=4 then 1 else 0 : Int) : ZMod p)*r^4 = port r t := by
    fin_cases t <;> simp (config := {decide := true}) [port]
  simp only [triple,Counts.value,weight,Int.cast_add]
  linear_combination unit i+unit j+unit k

private theorem no_small {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) :
    p≠2 ∧ p≠3 ∧ p≠5 := by
  have pow5 : r^5=1 := ord ▸ pow_orderOf_eq_one r
  have rn : r≠0 := by rintro rfl; norm_num at pow5
  have d := ZMod.orderOf_dvd_card_sub_one rn
  rw [ord] at d
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> norm_num at d

/-- Outside four prime characteristics, the sum of three fifth roots of
unity determines all five colour multiplicities, allowing repetitions. -/
theorem three_sum_colours {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (i j k l m n : Colour)
    (sum : port r i+port r j+port r k = port r l+port r m+port r n) :
    triple i j k=triple l m n := by
  let x:=triple i j k
  let y:=triple l m n
  have eqv : x.value r = y.value r := by simpa only [x,y,value_triple] using sum
  have zd : (diff x y).value r=0 := by
    simpa only [diff,Counts.value,Int.cast_sub] using
      (show (x.a-y.a : ZMod p)+(x.b-y.b : ZMod p)*r+(x.c-y.c : ZMod p)*r^2+
        (x.d-y.d : ZMod p)*r^3+(x.e-y.e : ZMod p)*r^4=0 by
          dsimp [Counts.value] at eqv; linear_combination eqv)
  have nz := norm_vanish r ord _ zd
  have tested := List.all_eq_true.mp (List.all_eq_true.mp norm_table x (covered i j k)) y (covered l m n)
  rcases of_decide_eq_true tested with yes|⟨q,hq⟩
  · exact yes
  have fatal : ((exceptionProduct : Int) : ZMod p)^4=0 := by
    have hh := congrArg (fun z : Int => (z : ZMod p)) hq
    simpa only [Int.cast_pow,Int.cast_mul,nz,zero_mul] using hh
  have small:=no_small r ord
  have nzp (a : Nat) (pA : a.Prime) (diff : p≠a) : (a : ZMod p)≠0 := by
    intro ze
    have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp ze
    exact diff ((Nat.prime_dvd_prime_iff_eq Fact.out pA).mp dvd)
  have prodnz : ((exceptionProduct : Int) : ZMod p)≠0 := by
    simp only [exceptionProduct,Int.cast_mul,Int.cast_ofNat]
    repeat' apply mul_ne_zero
    all_goals first
      | exact nzp 2 (by decide) small.1
      | exact nzp 3 (by decide) small.2.1
      | exact nzp 5 (by decide) small.2.2
      | exact nzp 11 (by decide) exc.1
      | exact nzp 31 (by decide) exc.2.1
      | exact nzp 41 (by decide) exc.2.2.1
      | exact nzp 61 (by decide) exc.2.2.2
  exact (pow_ne_zero _ prodnz fatal).elim

private theorem appears : ∀ i j k t : Colour,
    0<weight i j k t ↔ t∈[i,j,k] := by decide

theorem three_sum_members {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (i j k l m n : Colour)
    (sum : port r i+port r j+port r k=port r l+port r m+port r n) :
    ∀t : Colour, t∈[i,j,k] → t∈[l,m,n] := by
  have eqv := three_sum_colours r ord exc i j k l m n sum
  intro t ht
  apply (appears _ _ _ _).mp
  have old := (appears _ _ _ _).mpr ht
  have wt : weight i j k t=weight l m n t := by
    fin_cases t <;> first | exact congrArg Counts.a eqv | exact congrArg Counts.b eqv |
      exact congrArg Counts.c eqv | exact congrArg Counts.d eqv | exact congrArg Counts.e eqv
  rwa [←wt]

end CubicTrap.HaarPentagon.ColourNorm
#print axioms CubicTrap.HaarPentagon.ColourNorm.three_sum_colours
#print axioms CubicTrap.HaarPentagon.ColourNorm.three_sum_members
