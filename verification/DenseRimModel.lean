import DenseElevenConditions

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

/-- The left copy of a matching port. -/
def leftLabel (r x : Nat) := if x < 55 then x else step r x 2

/-- The absence word stores one bit per left matching port. -/
def hasMatch (r absent x : Nat) := !absent.testBit (leftLabel r x)

def rimOK (r hh d absent b w : Nat) : Bool :=
  (List.range 5).all fun i =>
    let x := 5*b+i
    let t := if x=hole r hh then 0 else if x=0 ∨ x=d then 1 else 2
    (w.testBit ((i+4)%5)).toNat+(w.testBit i).toNat+(hasMatch r absent x).toNat == t

/-- Every rim edge must belong to a degree-compatible local pentagon word. -/
def allowed (r hh d absent x y : Nat) : Bool :=
  if y=step r x 2 then hasMatch r absent x
  else (List.range 32).any fun w => rimOK r hh d absent (x/5) w &&
    (((y==step r x 0) && w.testBit ((x%5+4)%5)) ||
     ((y==step r x 1) && w.testBit (x%5)))

end CubicTrap.HaarPentagon.DenseEleven
