import HaarStatic

namespace CubicTrap.HaarPentagon.Isolated
/-- Colours are numbered clockwise starting at the adjacent pair 0,1. The
only other permitted matching colour is 3. The five low bits of R record
the rim edges t -- t+1. -/
def rim (R : Fin 32) (t : Fin 5) : Bool := R.val.testBit t.val

def degree (R : Fin 32) (a b k : Bool) (t : Fin 5) : ℕ :=
  (rim R (t-1)).toNat + (rim R t).toNat +
    (if t=0 then a else if t=1 then b else if t=3 then k else false).toNat

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Full block free of endpoints. The missing rim prevents an isolated cycle. -/
theorem ordinary : ∀ (R : Fin 32) (a b k : Bool),
    (∀ c, degree R a b k c=2) → (∃ c, rim R c=false) →
    a=true ∧ b=true ∧ k=false ∧ rim R 0=false := by decide

/-- The hole is adjacent to the isolated port 3 and neither endpoint is in this block. -/
theorem hole_no_endpoint : ∀ (R : Fin 32) (a b : Bool) (h : Fin 5),
    (h=2 ∨ h=4) → (∀ c, degree R a b true c=if c=h then 0 else 2) → a≠b := by decide

/-- A full endpoint block at the other end of the colour-3 matching edge. -/
theorem opposite : ∀ (R : Fin 32) (a b : Bool) (z : Fin 5),
    (z=2 ∨ z=4) → (∀ c, degree R a b true c=if c=z then 1 else 2) →
    a=b ∧ (a=true → rim R 0=false) := by decide

/-- A third exceptional block containing just one endpoint and no colour-3 edge. -/
theorem other : ∀ (R : Fin 32) (a b : Bool) (z : Fin 5),
    (∀ c, degree R a b false c=if c=z then 1 else 2) → a≠b := by decide

/-- When the two neighbours of the missing port are internal, the isolated
matching edge at port 3 is compulsory. -/
theorem hole_forces : ∀ (R : Fin 32) (a b k : Bool) (h : Fin 5),
    degree R a b k h=0 → degree R a b k (h-1)=2 → degree R a b k (h+1)=2 →
    (h=2 ∨ h=4) ∧ k=true := by decide

/-- In a full block using the isolated match, at least one adjacent port
has degree strictly below 2 as soon as the isolated port has degree at most 2. -/
theorem low_neighbour : ∀ (R : Fin 32) (a b : Bool),
    degree R a b true 3≤2 → degree R a b true 2<2 ∨ degree R a b true 4<2 := by decide

/-- If the exceptional endpoint block uses its short 0--1 rim edge, the
degree profile fixes the whole long arc to which the repairing rotation applies. -/
theorem endpoint_arc : ∀ (R : Fin 32) (a b : Bool) (z : Fin 5),
    (∀ c, degree R a b false c=if c=z then 1 else 2) → rim R 0=true →
    (z=4 ∧ rim R 3=true ∧ rim R 2=true ∧ rim R 1=true ∧ rim R 0=true) ∨
    (z=2 ∧ rim R 2=true ∧ rim R 3=true ∧ rim R 4=true ∧ rim R 0=true) := by decide

end CubicTrap.HaarPentagon.Isolated
#print axioms CubicTrap.HaarPentagon.Isolated.ordinary
#print axioms CubicTrap.HaarPentagon.Isolated.hole_no_endpoint
#print axioms CubicTrap.HaarPentagon.Isolated.opposite
#print axioms CubicTrap.HaarPentagon.Isolated.other
#print axioms CubicTrap.HaarPentagon.Isolated.hole_forces
#print axioms CubicTrap.HaarPentagon.Isolated.low_neighbour
#print axioms CubicTrap.HaarPentagon.Isolated.endpoint_arc
