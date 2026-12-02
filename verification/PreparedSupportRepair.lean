import DonorEnumeration
import TransferCatalogRepair
import TransferOrdersBridge

namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange PentagonFactor WrongWay110
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev v := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev r : ZMod 11 := 4

set_option maxRecDepth 48000
set_option maxHeartbeats 16000000

theorem donor_orders_exact (U : List (Vertex 11)) :
    U ∈ donorOrders ↔ U.Perm (before.take 60) ∧ U.head?=some (v 75) ∧ EdgeChain (adj r) U := by
  constructor
  · intro listed
    have table : donorOrders.all (fun T => decide (T.Perm (before.take 60) ∧
        T.head?=some (v 75) ∧ T.Chain' (fun a b => adj r a b=true)))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp table _ listed)
  · rintro ⟨pm,root,lg⟩
    obtain ⟨T,rfl,hm,hd,nd,cl⟩ := donor_to_numbers pm root lg
    exact List.mem_map.mpr ⟨_,all_donor_labels hm hd nd cl,rfl⟩

/-- The same prepared vertex sets suffice for every pair of rooted legal
orders, including orders outside the component of the original witness. -/
theorem prepared_support_repair {U V : List (Vertex 11)}
    (up : U.Perm (before.take 60)) (uh : U.head?=some (v 75)) (ul : EdgeChain (adj r) U)
    (vp : V.Perm (before.drop 61)) (vh : V.head?=some (v 77)) (vl : EdgeChain (adj r) V) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 (U.reverse ++ v 76::V) :=
  listed_support_repair ((donor_orders_exact U).mpr ⟨up,uh,ul⟩) vp vh vl

theorem ten_distinct_donors : donorOrders.length=10 ∧ donorOrders.Nodup := by decide +kernel

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.donor_orders_exact
#print axioms CubicTrap.HaarPentagon.Transfer110.prepared_support_repair
