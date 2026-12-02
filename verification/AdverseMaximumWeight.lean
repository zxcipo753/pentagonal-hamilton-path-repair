import TricyclicRoutesMaximum
import AdverseWeightGeneral

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
variable {α ι : Type} {e : α → α → Bool}

/-- At a matching-count maximum there is one unit beyond the basic
attained-block weight, including when the maximum ends at the shield. -/
theorem adverse_maximum_weight [DecidableEq α] [DecidableEq ι] [Finite ι]
    (G : SimpleGraph α) (g : Frame α ι e) (simple : g.simplePorts)
    (rep : ∀ x y, e x y = true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let A := D.f 4::R
    let S := shieldBlocks g (H.f i) A
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P → S ⊆ O →
    ∀ W : ι → ℕ, (∀ v : O, W v.val + 2 =
      ((g.quotientGraph.induce O).neighborSet v).ncard + (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)) →
    ∃ t ∈ S, (t=g.block (H.f i) → 1≤W t) ∧ (t≠g.block (H.f i) → 3≤W t) := by
  classical
  intro P A S O nd law span safe bad inc W deg
  obtain ⟨Q,z,run,tip,_,alt⟩ := adverse_maximum_alternative G g simple rep H D center far outer K R head last nz
    nd law span safe bad
  let t := g.block z
  have ht : t∈S := ⟨Q,z,run,tip,rfl⟩
  let v : O := ⟨t,inc ht⟩
  have inA (x : α) (occ : Uses Q x (g.mate x)) : g.mate x∈A :=
    (reach_perm run.ordinary.reach).mem_iff.mp (uses_mem_right occ)
  have bound (B : Rim e g.mate) (atB : g.block (B.f 0)=t)
      (C : Finset (Fin 5)) (used : ∀j∈C,Uses Q (B.f j) (g.mate (B.f j))) :
      C.card ≤ W t + 2 := by
    have ct := CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R (D.f 4) v B atB C
      (fun j hj => inA _ (used j hj))
    exact ct.trans_eq (deg v).symm
  refine ⟨t,ht,?_⟩
  rcases alt with ⟨away,used⟩ | ⟨rfl,used,_⟩
  · have row : (frameRim g z).f 0=z := by simp [frameRim,CubicTrap.PentEscape.listing]
    have all := bound (frameRim g z) (congrArg g.block row) Finset.univ (fun j _=>used j)
    have five : (Finset.univ : Finset (Fin 5)).card=5 := by decide
    exact ⟨fun same=>False.elim (away same),fun _=>by omega⟩
  · have row : g.block (H.f 0)=t := (CubicTrap.PentagonFactor.rim_blocks g H i).symm
    let C := (Finset.univ : Finset (Fin 5)).filter (fun j=>j≠0 ∧ j≠i)
    have ct := bound H row C (fun j hj=>(used j).mpr (Finset.mem_filter.mp hj).2)
    have three : C.card=3 := by rcases far with rfl|rfl <;> decide
    exact ⟨fun _=>by omega,fun diff=>False.elim (diff rfl)⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_maximum_weight
