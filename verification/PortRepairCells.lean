import AllPortWalk
import PortDomainSearch
import AllAdverseRepair

namespace CubicTrap.HaarPentagon.DenseEleven
open ElevenAtlasCoverage

/-- The finite, executable statement for one multiplier, hole coordinate and
terminal label. Each compatible local matching assignment is tested. -/
def allCellCheck (r k d fuel : Nat) : Bool :=
  let rim:=rimTable (hole r k) d
  let ng:=neighbourArray r
  let trn:=transitions rim
  let test:=AllAdverse.cellTest r k fuel
  allAssignments r (initialDomains rim) (fun words=>allLeaf ng trn words d test)

theorem check_covers_every_order {r k d fuel : Nat} (hr : r∈[3,4,5,9])
    {P : List Nat} (ph : Physical r k 5 P) (last : P.getLast?=some d)
    (done_ : allCellCheck r k d fuel=true) :
    AllAdverse.cellTest r k fuel (PackedTurns.pair P)=true := by
  obtain ⟨A,words⟩:=actualWords r P
  let rim:=rimTable (hole r k) d
  have ad : Admits (initialDomains rim) A:=physical_domains hr ph last words
  have co : Consistent r A:=actual_consistency hr words
  have size : (initialDomains rim).size=22 := by simp [initialDomains]
  have good:=allAssignments_sound hr size ad co done_
  exact allLeaf_sound hr ph last words _ good

theorem all_orders_of_verified_cells (fuel : Nat)
    (done_ : ∀r∈[3,4,5,9],∀k∈[0,4],∀d : Fin 110,allCellCheck r k d.val fuel=true) :
    AllAdverse.AllCells := by
  intro r k P d hr hk ph last small
  refine ⟨fuel,check_covers_every_order hr ph last ?_⟩
  exact done_ r hr k (by rcases hk with rfl|rfl <;> simp) ⟨d,small⟩

end CubicTrap.HaarPentagon.DenseEleven
#print axioms CubicTrap.HaarPentagon.DenseEleven.check_covers_every_order
#print axioms CubicTrap.HaarPentagon.DenseEleven.all_orders_of_verified_cells
