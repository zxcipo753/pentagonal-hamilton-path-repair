import ColourTravel
import PrimeMatchings
import HaarFamily

namespace CubicTrap.HaarPentagon
open PentagonFactor

theorem prime_pair_spans {p : ℕ} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    {i j : Fin 5} (ne : i≠j) : PairSpans (frame r) i j := by
  intro S nonempty closed
  apply prime_pair_transitive (port r i) (port r j) (fun eqv => ne (port_inj r ord eqv)) S nonempty
  · intro x hx
    exact (closed (false,x) hx).1
  · intro x hx
    exact (closed (true,x) hx).1
  · intro x hx
    exact (closed (true,x) hx).2

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.prime_pair_spans
