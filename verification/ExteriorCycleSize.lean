import ExteriorWindowCount
import SevenRingWindow

namespace CubicTrap.PentagonFactor.CycleFlow
variable {ι : Type}

/-- In a graph of girth at least six, every simple circuit traversing
the six vertices of a hexagon while avoiding all edges between its vertices
has length at least twenty-one. -/
theorem exterior_cycle_size (G : SimpleGraph ι) (floor : 6≤G.girth)
    (b : Fin 6 → ι) (binj : Function.Injective b) (ring : ∀i,G.Adj (b i) (b (i+1)))
    {N : ℕ} [NeZero N] (size : 7≤N) (v : Fin N → ι) (vinj : Function.Injective v)
    (along : ∀t,G.Adj (v t) (v (t+1))) (off : ∀t i j,v t=b i → v (t+1)=b j → False)
    (visits : ∀i,∃t,v t=b i) :
    21≤N :=
  exterior_window_count G b binj size v vinj along off visits (seven_ring_window G floor b binj ring)

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.exterior_cycle_size
