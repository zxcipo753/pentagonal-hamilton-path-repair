import RotationCount

namespace CubicTrap.Alternating
open TwoExchange
open private TwoExchange.core TwoExchange.coreInterior TwoExchange.placed
  TwoExchange.place TwoExchange.back from CorridorHole

/-- The vertex immediately after the reflected corridor in reverse path order. -/
def stripHead (t : ℕ) : V (modulus t) := (((20+6*t : ℕ) : ZMod (modulus t)),3)

private theorem last_reduced (t : ℕ) :
    reduce (modulus t) (TwoExchange.place t (-6,3)) = stripHead t := by
  apply Prod.ext
  · change (((-6*(t:ℤ)+(-6) : ℤ) : ZMod (modulus t))) = ((20+6*t : ℕ) : ZMod (modulus t))
    have hm : ((12*t+26 : ℕ) : ZMod (modulus t)) = 0 := ZMod.natCast_self _
    push_cast at hm ⊢
    linear_combination -hm
  · rfl

theorem stripConnector (t : ℕ) : ∃ T,
    ((middle t).map (reduce (modulus t))).reverse =
      (((bridge t).map (twist t)).map (reduce (modulus t))) ++ [stripHead t] ++ T := by
  simp only [middle,TwoExchange.placed,TwoExchange.core,TwoExchange.back,List.map_append,List.map_reverse,List.reverse_append,
    List.reverse_reverse,List.map_cons,List.map_nil,List.reverse_singleton,last_reduced,List.append_assoc]
  exact ⟨_,rfl⟩

theorem stripHead_adj (t : ℕ) : adj (hole t) (stripHead t) = true := by
  apply adj_symm
  apply adj_iff.mpr
  right; left
  apply Prod.ext
  · change (((-6*(t:ℤ)-5 : ℤ) : ZMod (modulus t))) = ((20+6*t : ℕ) : ZMod (modulus t))+1
    have hm : ((12*t+26 : ℕ) : ZMod (modulus t)) = 0 := ZMod.natCast_self _
    push_cast at hm ⊢
    linear_combination -hm
  · rfl
end CubicTrap.Alternating
