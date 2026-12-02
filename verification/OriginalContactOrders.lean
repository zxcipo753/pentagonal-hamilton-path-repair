import OriginalContactData
namespace CubicTrap.HaarPentagon.OriginalContact110
open Posa PosaExchange Alternating SharpRepair PentagonFactor NatPathCheck
open Transfer110 (firstArm secondArm)
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

private theorem project (E : V → V → Bool) (N : Nbr) (pool : List V)
    (table : pool.all (fun a => pool.all (fun b => !(E a b) || edge N (lab a) (lab b)))=true)
    {P : List V} (chain : EdgeChain E P) (inside : ∀a∈P,a∈pool) :
    EdgeChain (edge N) (P.map lab) := by
  induction P with
  | nil => simp [EdgeChain]
  | cons x P ih =>
    cases P with
    | nil => simp [EdgeChain]
    | cons y ys =>
      obtain ⟨ed,tl⟩ := List.chain'_cons.mp chain
      have entry:=List.all_eq_true.mp (List.all_eq_true.mp table x (inside _ (.head _))) y
        (inside _ (.tail _ (.head _)))
      exact List.chain'_cons.mpr ⟨by simpa only [ed,Bool.not_true,Bool.false_or] using entry,
        ih tl (fun a ha => inside a (.tail _ ha))⟩

private theorem catalogue_mem (U pool : List V) (N : Nbr) (E : V → V → Bool)
    (nums : List Nat) (root k : Nat) (catalogue : List (List Nat))
    (p : U.Perm pool) (hd : U.head?=some (vtx root)) (lg : EdgeChain E U)
    (numbered : (pool.map lab).Perm nums) (nodup : nums.Nodup) (idRoot : lab (vtx root)=root)
    (table : pool.all (fun a => pool.all (fun b => !(E a b) || edge N (lab a) (lab b)))=true)
    (len : nums.length=k+1)
    (exactTable : enumerate N k root (bitMask (nums.erase root)) [] []=catalogue) :
    U.map lab ∈ catalogue := by
  have pm := (p.map lab).trans numbered
  have chain := project E N pool table lg (fun _ h => p.mem_iff.mp h)
  have headn : (U.map lab).head?=some root := by rw [List.head?_map,hd]; exact congrArg some idRoot
  obtain ⟨S,form⟩:=List.head?_eq_some_iff.mp headn
  rw [form] at pm chain ⊢
  have size : S.length=k := by have q:=pm.length_eq.trans len; simpa using q
  have bits : ∀j,(bitMask (nums.erase root)).testBit j=true ↔ j∈S := by
    intro j
    rw [bitMask_spec]
    simpa using ((pm.erase root).mem_iff (a:=j)).symm
  have got:=enumerate_complete N root (bitMask (nums.erase root)) [] [] S (pm.nodup_iff.mpr nodup) chain bits
  simpa [size,exactTable] using got

private theorem exhaustive_left :
    enumerate leftNbr 80 75 (bitMask (leftPool.erase 75)) [] []=List.ofFn donorRows := by decide +kernel

/-- All physical rooted orders on the original supports, with colour four
absent on the 81-vertex arm. The 27-vertex arm needs no colour restriction. -/
theorem original_orders {U V' : List V}
    (pu : U.Perm firstArm) (pv : V'.Perm secondArm)
    (hu : U.head?=some (vtx 75)) (hv : V'.head?=some (vtx 77))
    (lu : EdgeChain fourEdge U) (lv : EdgeChain G V') :
    (∃i, U=(donorRows i).map vtx) ∧ V'=recipientRow.map vtx := by
  have l:=catalogue_mem U firstArm leftNbr fourEdge leftPool 75 80 (List.ofFn donorRows)
    pu hu lu (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) exhaustive_left
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp l
  have r:=catalogue_mem V' secondArm rightNbr G rightPool 77 26 [recipientRow]
    pv hv lv (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have idv : ∀v : V,vtx (lab v)=v := by decide +kernel
  have eqv : V'.map lab=recipientRow := List.mem_singleton.mp r
  exact ⟨⟨i,by simpa [List.map_map,Function.comp_def,idv] using congrArg (List.map vtx) hi.symm⟩,
    by simpa [List.map_map,Function.comp_def,idv] using congrArg (List.map vtx) eqv⟩

end CubicTrap.HaarPentagon.OriginalContact110
#print axioms CubicTrap.HaarPentagon.OriginalContact110.original_orders
