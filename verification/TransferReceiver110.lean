import TransferReceiver
import Transfer110
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev v := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev r : ZMod 11 := 4
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000

/-- At the prepared cut, every legal order of the recipient support rooted
at 77 ends at 89, including those unreachable by protected rooted moves. -/
theorem forced_contact_110 {Q : List (Vertex 11)} (perm : Q.Perm (before.drop 61))
    (head : Q.head?=some (v 77)) (leg : EdgeChain (adj r) Q) :
    Q.getLast?=some (v 89) := by
  let C := ringAt r (v 88)
  have centre : C.f 1=v 89 := by decide +kernel
  have ds : (before.drop 61).Nodup := by decide +kernel
  have present : C.f 1∈before.drop 61 := by decide +kernel
  have miss : (frame r).mate (C.f 1)∉before.drop 61 := by decide +kernel
  have gap : C.f 2∉before.drop 61 := by decide +kernel
  rw [←centre]
  apply receiver_forced_tip (frame r) C (perm.nodup_iff.mpr ds) leg
    (perm.mem_iff.mpr present)
  · rw [head]
    decide +kernel
  · exact fun x => miss (perm.mem_iff.mp x)
  · exact .inr (fun x => gap (perm.mem_iff.mp x))

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.forced_contact_110
