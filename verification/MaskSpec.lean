import IsolatedMasks
import IsolatedCross
open scoped Classical
namespace CubicTrap.HaarPentagon.Isolated
open Posa PosaExchange Alternating SharpRepair PentagonFactor
variable {p : ℕ}
abbrev atPort (B : Block p) (i t : Fin 5) : Vertex p := (B,i+t)
def ext (a b k : Bool) (t : Fin 5) := if t=0 then a else if t=1 then b else if t=3 then k else false
def ThreeUsed (r : ZMod p) (P : List (Vertex p)) (i : Fin 5) := ∀v,Uses P v (mate r v) →
    v.2=i ∨ v.2=i+1 ∨ v.2=i+3

structure MaskAt (r : ZMod p) (P : List (Vertex p)) (h : Vertex p) (B : Block p) (i : Fin 5) where
  R : Fin 32
  a : Bool
  b : Bool
  k : Bool
  rim_iff : ∀t, rim R t=true ↔ Uses P (atPort B i t) (atPort B i (t+1))
  ext_iff : ∀t, ext a b k t=true ↔ Uses P (atPort B i t) (mate r (atPort B i t))
  degrees : ∀t, degree R a b k t=if atPort B i t=h then 0 else if IsEnd P (atPort B i t) then 1 else 2
  gap : ∃t, rim R t=false
end CubicTrap.HaarPentagon.Isolated
