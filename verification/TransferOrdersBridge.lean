import DonorSupportNumbers
import Transfer110
namespace CubicTrap.HaarPentagon.Transfer110
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private CubicTrap.HaarPentagon.Saturated110.vertex from Saturated110
private abbrev vtx := CubicTrap.HaarPentagon.Saturated110.vertex
private abbrev param : ZMod 11 := 4
private def label (x : Vertex 11) : Nat :=
  (if x.1.1 then 55 else 0) + 5*x.1.2.val + x.2.val
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

private theorem induced_chain (N : Nat → List Nat) (pool : List (Vertex 11))
    (table : pool.all (fun x => pool.all (fun y =>
      !(adj param x y) || NatPathCheck.edge N (label x) (label y)))=true)
    {P : List (Vertex 11)} (chain : EdgeChain (adj param) P)
    (inside : ∀x∈P,x∈pool) :
    EdgeChain (NatPathCheck.edge N) (P.map label) := by
  induction P with
  | nil => simp [EdgeChain]
  | cons x P ih =>
    cases P with
    | nil => simp [EdgeChain]
    | cons y ys =>
      obtain ⟨edge,tail⟩:=List.chain'_cons.mp chain
      apply List.chain'_cons.mpr
      refine ⟨?_,ih tail (fun z hz => inside _ (.tail _ hz))⟩
      have hx:=List.all_eq_true.mp table _ (inside x (.head _))
      have xy:=List.all_eq_true.mp hx _ (inside y (.tail _ (.head _)))
      simpa only [edge,Bool.not_true,Bool.false_or] using xy

/-- Project any physical donor order at the prepared cut to a simple
Hamilton order of the induced integer-labelled support. -/
theorem donor_to_numbers {U : List (Vertex 11)} (perm : U.Perm (before.take 60))
    (root : U.head?=some (vtx 75)) (lg : EdgeChain (adj param) U) :
    ∃T : List Nat, T.map vtx=U ∧ T.Perm donorPool ∧ T.head?=some 75 ∧
      T.Nodup ∧ EdgeChain (NatPathCheck.edge donorNeighbours) T := by
  have back : ∀x : Vertex 11, vtx (label x)=x := by decide +kernel
  have sort : ((before.take 60).map label).Perm donorPool := by decide +kernel
  have pm := (perm.map label).trans sort
  refine ⟨U.map label,?_,pm,?_,pm.nodup_iff.mpr (by decide +kernel),?_⟩
  · simp [List.map_map,Function.comp_def,back]
  · rw [List.head?_map,root]
    decide +kernel
  · exact induced_chain donorNeighbours (before.take 60) (by decide +kernel) lg
      (fun _ hx => perm.mem_iff.mp hx)

end CubicTrap.HaarPentagon.Transfer110
#print axioms CubicTrap.HaarPentagon.Transfer110.donor_to_numbers
