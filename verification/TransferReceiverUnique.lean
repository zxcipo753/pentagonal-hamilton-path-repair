import TransferOrdersBridge
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange Alternating SharpRepair PentagonFactor NatPathCheck
open private CubicTrap.HaarPentagon.Transfer110.label CubicTrap.HaarPentagon.Transfer110.induced_chain from TransferOrdersBridge
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev lab := CubicTrap.HaarPentagon.Transfer110.label
private abbrev vtx := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev param : ZMod 11 := 4

private def receiverPool : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 80, 81, 82, 83, 84, 87, 88, 89]
private def receiverNeighbours : Nat → List Nat
  | 0 => [4, 60]
  | 2 => [3, 82]
  | 3 => [2, 4]
  | 4 => [0, 3, 74]
  | 5 => [6, 9, 65]
  | 6 => [5, 7, 81]
  | 7 => [6, 8, 87]
  | 8 => [7, 9]
  | 9 => [5, 8]
  | 40 => [41, 44]
  | 41 => [40, 42, 61]
  | 42 => [41, 43, 67]
  | 43 => [42, 44, 88]
  | 44 => [40, 43]
  | 45 => [46, 49]
  | 46 => [45, 47, 66]
  | 47 => [46, 48, 72]
  | 48 => [47, 49]
  | 49 => [45, 48, 64]
  | 50 => [51, 54]
  | 51 => [50, 52, 71]
  | 52 => [51, 53, 77]
  | 53 => [52, 54]
  | 54 => [50, 53, 69]
  | 60 => [0, 61, 64]
  | 61 => [41, 60, 62]
  | 62 => [61, 63]
  | 63 => [62, 64]
  | 64 => [49, 60, 63]
  | 65 => [5, 66, 69]
  | 66 => [46, 65, 67]
  | 67 => [42, 66, 68]
  | 68 => [67, 69]
  | 69 => [54, 65, 68]
  | 70 => [71, 74]
  | 71 => [51, 70, 72]
  | 72 => [47, 71, 73]
  | 73 => [72, 74]
  | 74 => [4, 70, 73]
  | 77 => [52]
  | 80 => [81, 84]
  | 81 => [6, 80, 82]
  | 82 => [2, 81, 83]
  | 83 => [82, 84]
  | 84 => [80, 83]
  | 87 => [7, 88]
  | 88 => [43, 87, 89]
  | 89 => [88]
  | _ => []
private def unused := receiverPool.erase 77
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

/-- The fixed support of the receiving arm has exactly one legal order
rooted at 77. This quantifies over all permutations of the support. -/
theorem unique_receiving_order {V : List (Vertex 11)} (pm : V.Perm (before.drop 61))
    (root : V.head?=some (vtx 77)) (chain : EdgeChain (adj param) V) : V=before.drop 61 := by
  let T:=V.map lab
  have sort : ((before.drop 61).map lab).Perm receiverPool := by decide +kernel
  have perm : T.Perm receiverPool := (pm.map lab).trans sort
  have hd : T.head?=some 77 := by
    rw [show T=V.map lab from rfl,List.head?_map,root]
    decide +kernel
  have num : EdgeChain (edge receiverNeighbours) T :=
    CubicTrap.HaarPentagon.Transfer110.induced_chain receiverNeighbours (before.drop 61)
      (by decide +kernel) chain (fun _ hx => pm.mem_iff.mp hx)
  have nd := perm.nodup_iff.mpr (show receiverPool.Nodup by decide +kernel)
  have unique : ∀ S : List Nat, (77::S).Perm receiverPool → (77::S).Nodup →
      EdgeChain (edge receiverNeighbours) (77::S) → 77::S=(before.drop 61).map lab := by
    intro S sp dn lg
    have len : S.length=47 := by have t:=sp.length_eq; change S.length+1=48 at t; omega
    have bits : ∀j, (bitMask unused).testBit j=true ↔ j∈S := by
      intro j
      rw [bitMask_spec]
      simpa [unused] using ((sp.erase 77).mem_iff (a:=j)).symm
    have ent:=enumerate_complete receiverNeighbours 77 (bitMask unused) [] [] S dn lg bits
    have tab : enumerate receiverNeighbours 47 77 (bitMask unused) [] []=[(before.drop 61).map lab] := by decide +kernel
    rw [len,tab] at ent
    simpa using ent
  obtain ⟨S,form⟩ := List.head?_eq_some_iff.mp hd
  have eqs := form.trans (unique S (form ▸ perm) (form ▸ nd) (form ▸ num))
  have back : ∀x : Vertex 11, vtx (lab x)=x := by decide +kernel
  simpa [T,List.map_map,Function.comp_def,back] using congrArg (List.map vtx) eqs
end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.unique_receiving_order
