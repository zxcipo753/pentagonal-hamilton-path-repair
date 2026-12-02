import PhysicalCycleBalance
import CycleWeightPacking

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
variable {α ι : Type} {e : α → α → Bool} {n : ℕ}

/-- A failed adverse repair pays at least one unit of strict-tail cycle
rank per vertex of any attained quotient cycle through the shield whose
nonshield blocks have no other attained exit. -/
theorem shielding_cycle_rank_bound [DecidableEq α] [DecidableEq ι] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    ∀ b : Fin (n+3) → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    (∀j,b j∈S) → n+3 ≤ Nat.card (g.quotientGraph.induce O).edgeSet + 1 - Nat.card O := by
  classical
  intro P T S O nd law span safe bad b inj shield along pair inc
  let k := Nat.card (g.quotientGraph.induce O).edgeSet - Nat.card O
  have edgeCap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O+k := by dsimp [k]; omega
  obtain ⟨loc,W,budget,deg,one,two⟩ := adverse_weight_budget_general k G g simple rep H D center far outer K R
    head lastK nz nd law span safe bad edgeCap
  obtain ⟨balance,C,three,resident⟩ := cycle_sparse_balance G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad b inj shield along pair (inc 0) (inc 1)
  let V := Fin (n+3)
  let thin (j : V) := SparseTerminal g (H.f i) T (D.f 4) (b j)
  let allResident (j : V) := ∀v,g.block v=b j → g.mate v∈T
  let atBlock (j : V) : O := ⟨b j,loc (inc j)⟩
  have blockB (j : V) (B : Rim e g.mate) (atB : g.block (B.f 0)=b j) (C : Finset (Fin 5))
      (res : ∀i∈C,g.mate (B.f i)∈T) : C.card ≤ W (b j)+2 :=
    (CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R (D.f 4) (atBlock j) B atB C res).trans_eq (deg (atBlock j)).symm
  have start : g.block (H.f 0)=b 0 := (CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans shield.symm
  have shieldWt := blockB 0 H start C resident
  have shieldOne : 1 ≤ W (b 0) := by omega
  have dense (j : V) (sat : allResident j) : 3≤W (b j) := by
    obtain ⟨_,z,_,_,bz⟩ := inc j
    let B := frameRim g z
    have bz0 : g.block (B.f 0)=b j := by simpa [B,frameRim,CubicTrap.PentEscape.listing] using bz
    have cost := blockB j B bz0 Finset.univ (fun i _ => sat _ ((CubicTrap.PentagonFactor.rim_blocks g B i).trans bz0))
    have five : (Finset.univ : Finset (Fin 5)).card=5 := by decide
    omega
  have cmp : (Finset.univ.filter thin).card ≤ (Finset.univ.filter (fun j : V=>j≠0 ∧ 3≤W (b j))).card := by
    apply balance.trans
    apply Finset.card_le_card
    intro j hj
    obtain ⟨_,ne,sat⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,dense j sat⟩
  have paid := cycle_weight_packing (Set.univ : Set V) thin 0 (fun j => W (b j)) k (Set.mem_univ _)
    (fun s => s.choose_spec.2.2.1 shield)
    (by intro J; have total := budget (J.image b)
        rw [Finset.sum_image (fun x _ y _ h=>inj h)] at total
        exact total)
    shieldOne
    (fun j _ ne => one _ (inc j) (fun eqv=>ne (inj (eqv.trans shield.symm))))
    (fun j _ ne sp => two _ (inc j) (fun eqv=>ne (inj (eqv.trans shield.symm))) sp)
    (by simpa only [Set.univ_inter,Set.ncard_eq_toFinset_card',Set.toFinset_setOf] using cmp)
  have count : n+3 ≤ k+1 := by simpa [V,Set.ncard_univ,Nat.card_eq_fintype_card] using paid
  dsimp [k] at count
  omega

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.shielding_cycle_rank_bound
