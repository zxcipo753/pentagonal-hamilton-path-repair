import DonorSupportNumbers
namespace CubicTrap.HaarPentagon.Transfer110
open PentagonFactor.NatPathCheck Posa PosaExchange
private def unused := donorPool.erase 75

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem catalogue :
    enumerate donorNeighbours 59 75 (bitMask unused) [] [] = donorLabels := by
  decide +kernel

/-- Every rooted Hamiltonian order on the prepared induced support occurs
in the ten-row donor table. -/
theorem all_donor_labels {T : List Nat} (pm : T.Perm donorPool)
    (hd : T.head?=some 75) (nd : T.Nodup) (lg : List.Chain' (fun a b => edge donorNeighbours a b=true) T) :
    T∈donorLabels := by
  obtain ⟨S,rfl⟩ := List.head?_eq_some_iff.mp hd
  have len : S.length=59 := by have t:=pm.length_eq; change S.length+1=60 at t; omega
  have rest : ∀ j, (bitMask unused).testBit j=true ↔ j∈S := by
    intro j
    rw [bitMask_spec]
    have p := pm.erase 75
    simpa [unused] using (p.mem_iff (a:=j)).symm
  have cert := enumerate_complete donorNeighbours 75 (bitMask unused) [] [] S nd lg rest
  rw [len,catalogue] at cert
  simpa using cert

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.all_donor_labels
