import DenseRimModel

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

/-- In a regular right block at most one matching edge is absent.
At most three matching edges can be absent in an endpoint colour, and at
most two can be absent in any other colour. -/
def nextOK (r e : Nat) (A : List Nat) (x : Nat) : Bool :=
  (let b := step r x 2 / 5
   b == step r 2 2 / 5 || A.all (fun y => step r y 2 / 5 != b)) &&
  (A.countP (fun y => y%5 == x%5) < (if x%5=0 ∨ x%5=e then 3 else 2))

def maskWord : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| maskWord xs

/-- Each remaining left block supplies its unique absent matching edge. -/
def branchMasks (r e : Nat) : List Nat → List Nat → List Nat
  | [], A => [maskWord A]
  | b::bs, A => (List.range 5).flatMap fun c =>
      let x := 5*b+c
      if nextOK r e A x then branchMasks r e bs (x::A) else []

def openBlocks (r hh : Nat) := (List.range 11).filter fun b => 0<b ∧ b≠hole r hh / 5

def candidateMasks (r hh e : Nat) :=
  branchMasks r e (openBlocks r hh) [2,3,hole r hh]

end CubicTrap.HaarPentagon.DenseEleven
