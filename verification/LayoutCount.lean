import PortLayout

namespace CubicTrap.PentagonFactor.TileCertificate

private def binaryRows (ev od : Fin 6) : List Bool := do
  let s ← [false,true]
  let t ← [false,true]
  let a ← [false,true]
  let b ← [false,true]
  let c ← [false,true]
  let d ← [false,true]
  return passes (encode ev od s t a b c d)

private def flags : List Bool := (List.finRange 6).flatMap (fun ev=>
  (List.finRange 6).flatMap (binaryRows ev))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
/-- The count is over port encodings before instantiating any physical corridors. -/
theorem encoded_layout_count : flags.length=2304 ∧ flags.count true=176 := by decide +kernel

end CubicTrap.PentagonFactor.TileCertificate
#print axioms CubicTrap.PentagonFactor.TileCertificate.encoded_layout_count
