import DenseRimModel

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

private def degreeAt (r hh d absent b i : Nat) :=
  let x := 5*b+i
  (if x=hole r hh then 0 else if x=0 ∨ x=d then 1 else 2) - (hasMatch r absent x).toNat

private def rimDegree (w i : Nat) :=
  (w.testBit ((i+4)%5)).toNat+(w.testBit i).toNat

private def reconstruct (s t u v a : Nat) : Nat :=
  let b := s-a
  let c := t-b
  let d := u-c
  let e := v-d
  a+2*b+4*c+8*d+16*e

private def guessRim (r hh d absent b a : Nat) :=
  let n := degreeAt r hh d absent b
  reconstruct (n 1) (n 2) (n 3) (n 4) a

private theorem recovers : ∀w : Fin 32,
    reconstruct (rimDegree w 1) (rimDegree w 2) (rimDegree w 3) (rimDegree w 4)
      (w.val.testBit 0).toNat=w.val := by decide +kernel

private theorem guess_contains {r hh d absent b w : Nat} (small : w<32) (ok : rimOK r hh d absent b w=true) :
    w=guessRim r hh d absent b 0 ∨ w=guessRim r hh d absent b 1 := by
  have eqv (i : Nat) (bound : i<5) : degreeAt r hh d absent b i=rimDegree w i := by
    have act := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
    simp only [beq_iff_eq] at act
    dsimp only [degreeAt,rimDegree]
    omega
  have found : guessRim r hh d absent b (w.testBit 0).toNat=w := by
    simp only [guessRim,eqv 1 (by decide),eqv 2 (by decide),eqv 3 (by decide),eqv 4 (by decide)]
    exact recovers ⟨w,small⟩
  cases h : w.testBit 0 <;> simp [h] at found
  · exact .inl found.symm
  · exact .inr found.symm

/-- On a pentagon the first rim bit determines each successive one from the
target degrees. Every feasible word is one of these two reconstructions. -/
def testRims (r hh d absent b : Nat) (p : Nat→Bool) : Bool :=
  let u := guessRim r hh d absent b 0
  let v := guessRim r hh d absent b 1
  (rimOK r hh d absent b u && p u) || (rimOK r hh d absent b v && p v)

theorem testRims_of_word {r hh d absent b w : Nat} {p : Nat→Bool} (small : w<32)
    (ok : rimOK r hh d absent b w=true) (use : p w=true) : testRims r hh d absent b p=true := by
  rcases guess_contains small ok with eqv|eqv <;> subst w <;> simp [testRims,ok,use]

def fastAllowed (r hh d absent x y : Nat) : Bool :=
  if y=step r x 2 then hasMatch r absent x
  else testRims r hh d absent (x/5) fun w =>
    ((y==step r x 0) && w.testBit ((x%5+4)%5)) || ((y==step r x 1) && w.testBit (x%5))

theorem fastAllowed_of_allowed {r hh d absent x y : Nat}
    (ok : allowed r hh d absent x y=true) : fastAllowed r hh d absent x y=true := by
  unfold allowed at ok
  unfold fastAllowed
  split
  next h => simpa [h] using ok
  next h =>
    simp only [h,if_false] at ok
    obtain ⟨w,small,test⟩ := List.any_eq_true.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    exact testRims_of_word (List.mem_range.mp small) a b

end CubicTrap.HaarPentagon.DenseEleven
