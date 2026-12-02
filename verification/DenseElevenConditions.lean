import ElevenAtlasCoverage

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

/-- The matched pair at a physical label occurs in either orientation. -/
def Used (r : Nat) (P : List Nat) (x : Nat) : Prop :=
  Follows P x (step r x 2) ∨ Follows P (step r x 2) x

/-- Every selection of four left matching ports of one end colour, or three of
another colour, contains a used matching edge. -/
def Hits (r e : Nat) (P : List Nat) : Prop :=
  ∀ c, c<5 → ∀ I : List Nat, I.Nodup → (∀i∈I,i<11) →
    I.length = (if c=0 ∨ c=e then 4 else 3) → ∃i∈I, Used r P (5*i+c)

/-- At the outer block the three available matches are used. In every other
block apart from the shield block, at most one matching port can be unused. -/
def Saturated (r : Nat) (P : List Nat) : Prop :=
  (∀i∈[0,1,4], Used r P i) ∧
    ∀b, b<22 → b≠0 → b≠step r 2 2 / 5 → ∀i j : Nat, i<5 → j<5 → i≠j →
      Used r P (5*b+i) ∨ Used r P (5*b+j)

end CubicTrap.HaarPentagon.DenseEleven
