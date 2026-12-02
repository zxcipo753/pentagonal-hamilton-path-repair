import MarkedTipOrder
import PhysicalCyclePorts
import TwentyFourBlockRepair

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.ShieldPort Posa PosaExchange Alternating SharpRepair PentEscape
variable {p : ℕ}

/-- Indexed physical rows of the rank-six equality order. The root row
contains only the starting port of the protected suffix. -/
structure Physical25 (r : ZMod p) (H D : Rim (adj r) (mate r)) (i : Fin 5)
    (R : List (Vertex p)) where
  b : Fin 6 → Block p
  c : Fin 6 → Fin 5
  v : Fin 26 → Block p
  d : Fin 26 → Fin 5
  Y : Fin 26 → List (Vertex p)
  binj : Function.Injective b
  vinj : Function.Injective v
  shield : b 0=(H.f i).1
  endSite : v 25=b 0
  ring : ∀j,cross r (b j) (c j)=b (j+1)
  spine : ∀j,cross r (v j) (d j)=v (j+1)
  off : ∀t j k,v t=b j → v (t+1)=b k → False
  visits : ∀j,∃t,v t=b j
  sides : (c 0=(H.f 1).2 ∧ c 5=(H.f 4).2) ∨ (c 0=(H.f 4).2 ∧ c 5=(H.f 1).2)
  shieldIn : d 24=(H.f (-i)).2
  shieldOut : d 25=(H.f i).2
  near : ∀t, v t∈Set.range b → d t=d (t-1)+1 ∨ d (t-1)=d t+1
  spell : ∀t, v t∈Set.range b → Y t=(List.finRange 5).map
    (fun k=>(v t,d (t-1)+k*(d (t-1)-d t)))
  run : ShieldRoot (frame r) (H.f i) (D.f 4::R) (List.ofFn Y).flatten
  privatePort : ∀t j, v t=b j → j≠0 → ∀k : Fin 5, k≠d (t-1) → k≠d t →
    k≠c j → k≠c (j-1) → mate r (b j,k)∉D.f 4::R

end CubicTrap.HaarPentagon
