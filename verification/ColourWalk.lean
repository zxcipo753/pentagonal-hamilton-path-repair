import ColourTravel

namespace CubicTrap.PentagonFactor
variable {α ι : Type} {e : α → α → Bool}

/-- A walk in the two selected directions of the quotient, with exact length. -/
inductive ColourWalk (g : Frame α ι e) (i j : Fin 5) (start : ι) : ℕ → ι → Prop where
  | nil : ColourWalk g i j start 0 start
  | left {n b} : ColourWalk g i j start n b → ColourWalk g i j start (n+1) (g.colourStep b i)
  | right {n b} : ColourWalk g i j start n b → ColourWalk g i j start (n+1) (g.colourStep b j)

end CubicTrap.PentagonFactor
