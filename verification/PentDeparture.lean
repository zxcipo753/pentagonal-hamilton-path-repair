import PentReach
import PentMatchingMove

namespace CubicTrap.PentagonFactor
variable {α ι : Type} {e : α → α → Bool}

/-- The source port is in block b. Some fixed-root rotation sequence reaches
the block of its matching mate at the active end. -/
def Departure (g : Frame α ι e) (p : List α) (b : ι) (u : α) : Prop :=
  g.block u = b ∧ ∃ q, Rooted e p q ∧ q.getLast?.map g.block = some (g.block (g.mate u))

end CubicTrap.PentagonFactor
