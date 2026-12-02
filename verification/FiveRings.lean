import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CubicTrap.HoleSubdivision.HoleGraph
variable {V : Type} (G : SimpleGraph V)

/-- An oriented five-cycle with its vertices written in cyclic order. -/
def Ring5 (a b c d e : V) : Prop :=
  [a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a

/-- The support of a five-cycle through a specified vertex. -/
def FiveAt (v : V) (S : Set V) : Prop :=
  ∃ a b c d, Ring5 G v a b c d ∧ S={v,a,b,c,d}

def OnePentagon : Prop := ∀ v, ∃! S, FiveAt G v S

end CubicTrap.HoleSubdivision.HoleGraph
