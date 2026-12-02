import EntryWord
import StripConnector

namespace CubicTrap.Alternating
open TwoExchange EntryWord

private def reflectRoom (x : V 0) : V 0 := ((19 : ℤ) - height x, A x.2)

private theorem reflect_reduces (t : ℕ) (x : V 0) :
    reduce (modulus t) (twist t x) = reduce (modulus t) (reflectRoom x) := by
  apply Prod.ext
  · change (((-12*(t:ℤ)-7-height x : ℤ) : ZMod (modulus t))) = ((19-height x : ℤ) : ZMod (modulus t))
    have hm : ((12*t+26 : ℕ) : ZMod (modulus t)) = 0 := ZMod.natCast_self _
    push_cast at hm ⊢
    linear_combination -hm
  · rfl

private theorem reflect_codes : (sharpRoom true).map reflectRoom = rightCodes.map (atCode 0) := by
  decide

private theorem farRoom_eq (t : ℕ) :
    ((sharpRoom true).map (twist t)).map (reduce (modulus t)) =
      rightCodes.map (atCode (modulus t)) := by
  simpa only [List.map_map, Function.comp_def, reflect_reduces,reduce_code] using
    congrArg (List.map (reduce (modulus t))) reflect_codes

/-- The thirteen entry rotations expose the first slab, or the central block at depth zero. -/
theorem entry_ready (t : ℕ) : ∃ H,
    Rotations adj 13 (afterOpen t)
      ((((bridge t).map (twist t)).map (reduce (modulus t))) ++ [stripHead t] ++
        H ++ [((19 : ZMod (modulus t)), (2 : Fin 6))]) := by
  have hc : finalCodes = finalCodes.dropLast ++ [116] := by decide
  have hz : atCode (modulus t) 116 = ((19 : ZMod (modulus t)), (2 : Fin 6)) := by rfl
  obtain ⟨T,hT⟩ := stripConnector t
  refine ⟨T ++ finalCodes.dropLast.map (atCode (modulus t)), ?_⟩
  rw [afterOpen_parts,farRoom_eq]
  have h := word_entry (modulus t) ((middle t).map (reduce (modulus t)))
  conv at h => rhs; rw [hT,hc,List.map_append]
  simpa only [List.map_cons,List.map_nil,hz,List.append_assoc] using h
end CubicTrap.Alternating
