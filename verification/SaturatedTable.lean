import SaturatedRouting
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape

/-- The mate of the port k+1 within the two exterior excursions determines
the pairing type relative to the root-linked port k. -/
def paired (I J : Pair) (x y : Port) : Bool :=
  (I==(x,y) || I==(y,x)) || (J==(x,y) || J==(y,x))

def pairedNeighbours (k : Port) (I J : Pair) : Bool := paired I J (k+1) (k-1)
def parallel (k : Port) (I J : Pair) : Bool := paired I J (k+1) (k+2)

def tipMask (k : Port) (I J : Pair) (t : Port) : Bool :=
  (t != k) && (if pairedNeighbours k I J then !rim k t
    else if parallel k I J then rim k t else true)

def exitMask (k : Port) (I J : Pair) (t : Port) : Bool :=
  (t != k) && (if pairedNeighbours k I J then true
    else if parallel k I J then !rim k t else rim k t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The three outside pairings give the exact sets of tips and crossing
pivots among all reorderings of the two exterior excursions. -/
theorem port_table : ∀ (k a b c d : Port), [k,a,b,c,d].Nodup →
    ∀t : Port, tip k (a,b) (c,d) t=tipMask k (a,b) (c,d) t ∧
      exitPort k (a,b) (c,d) t=exitMask k (a,b) (c,d) t := by decide

/-- Every port other than the unique root-linked one is reachable on at
least one side of its matching edge. -/
theorem covers {k a b c d t : Port} (nd : [k,a,b,c,d].Nodup) (nt : t≠k) :
    tip k (a,b) (c,d) t=true ∨ exitPort k (a,b) (c,d) t=true := by
  rw [(port_table _ _ _ _ _ nd t).1,(port_table _ _ _ _ _ nd t).2]
  have z : (t != k)=true := by simpa using nt
  cases h : pairedNeighbours k (a,b) (c,d) <;> cases h' : parallel k (a,b) (c,d) <;>
    cases h'' : rim k t <;> simp [tipMask,exitMask,h,h',h'',z]

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.port_table
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.covers
