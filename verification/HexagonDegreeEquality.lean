import CycleRankObstruction

namespace CubicTrap.PentagonFactor.CycleFlow
open Posa PosaExchange SharpRepair Alternating PentEscape ShieldPort
open private CubicTrap.PentagonFactor.ShieldPort.resident_degree from AdverseWeightGeneral
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

private theorem hexagon_demand {V : Type} [DecidableEq V] (b : Fin 6 → V)
    (inj : Function.Injective b) (W : V → ℕ)
    (budget : ∀C : Finset V, (∑v ∈ C, W v) ≤ 11)
    (shield : 1 ≤ W (b 0)) (ordinary : ∀j, j≠0 → 2≤W (b j)) :
    (∀j,W (b j)=(if j=0 then 1 else 2)) ∧
    (∀v,(∀j,b j≠v) → W v=0) := by
  classical
  let C := Finset.univ.image b
  have sum : (∑j : Fin 6, if j=0 then 1 else 2 : ℕ)=11 := by decide
  have lower (j : Fin 6) : (if j=0 then 1 else 2)≤W (b j) := by
    split_ifs with zero
    · exact zero ▸ shield
    · exact ordinary j zero
  have count : (∑ v ∈ C, W v) = ∑ j : Fin 6, W (b j) :=
    Finset.sum_image (fun _ _ _ _ eqv=>inj eqv)
  have upper := budget C
  have low := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun j _ =>lower j)
  rw [sum] at low
  have eqv : (∑j : Fin 6, if j=0 then 1 else 2 : ℕ)=∑j : Fin 6,W (b j) := by omega
  refine ⟨fun j => ((Finset.sum_eq_sum_iff_of_le (fun j _ =>lower j)).mp eqv j (Finset.mem_univ _)).symm,?_⟩
  intro v out
  have off : v∉C := by simpa [C] using out
  have all := budget (insert v C)
  rw [Finset.sum_insert off] at all
  omega

/-- In the rank-six hexagon with no sparse block, all available excess
degree is accounted for. After counting the root seam, the shield has
degree three, the other five hexagon vertices degree four, and every
occupied vertex outside the hexagon degree two. -/
theorem rank_six_hexagon_degrees [DecidableEq α] [DecidableEq ι] [Finite ι]
    (G : SimpleGraph α) (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (lastK : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    let O := tailOccupancy g R
    let d (v : O) := ((g.quotientGraph.induce O).neighborSet v).ncard+
      (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet+1-Nat.card O≤6 →
    ∀ b : Fin 6 → ι, Function.Injective b → b 0=g.block (H.f i) →
    (∀j,g.quotientGraph.Adj (b j) (b (j+1))) →
    (∀j,j≠0 → ∀v∈S,g.quotientGraph.Adj (b j) v → v=b (j-1) ∨ v=b (j+1)) →
    (∀j,b j∈S) → (∀j,j≠0 → ¬SparseTerminal g (H.f i) T (D.f 4) (b j)) →
    (∀j (v : O),v.val=b j → d v=if j=0 then 3 else 4) ∧
    (∀v : O,(∀j,b j≠v.val) → d v=2) := by
  classical
  intro P T S O d nd law span safe bad rank b inj shield along pair inc dense
  have edgeCap : Nat.card (g.quotientGraph.induce O).edgeSet ≤ Nat.card O+5 := by omega
  obtain ⟨loc,W,budget,deg,_,two⟩ := adverse_weight_budget_general 5 G g simple rep H D center far outer K R
    head lastK nz nd law span safe bad edgeCap
  obtain ⟨_,C,three,resident⟩ := cycle_sparse_balance (n:=3) G g simple rep H D center far outer K R head lastK nz
    nd law span safe bad b inj shield along pair (inc 0) (inc 1)
  let v : O := ⟨b 0,loc (inc 0)⟩
  have atShield : g.block (H.f 0)=b 0 := (CubicTrap.PentagonFactor.rim_blocks g H i).symm.trans shield.symm
  have bound := (CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R (D.f 4) v H atShield C resident).trans_eq (deg v).symm
  change C.card ≤ W (b 0)+2 at bound
  obtain ⟨on,off⟩ := hexagon_demand b inj W budget (by omega)
    (fun j ne => two _ (inc j) (fun eqv=>ne (inj (eqv.trans shield.symm))) (dense j ne))
  constructor
  · intro j z eqv
    have dz := (deg z).symm
    change d z = W z.val+2 at dz
    rw [dz,eqv,on]
    split_ifs <;> rfl
  · intro z out
    have dz := (deg z).symm
    change d z = W z.val+2 at dz
    simp [dz,off _ out]

/-- A pentagon of seam-corrected degree at most four has a missing partner
in the rooted tail. -/
theorem degree_four_missing_partner [DecidableEq ι] [Finite ι] (g : Frame α ι e)
    (simple : g.simplePorts) (R : List α) (root : α) (x : tailOccupancy g R) (z : α)
    (whereZ : g.block z=x.val)
    (low : ((g.quotientGraph.induce (tailOccupancy g R)).neighborSet x).ncard+
      (if x.val=g.block (g.mate root) then 1 else 0)≤4) :
    ∃u,g.block u=x.val ∧ g.mate u∉root::R := by
  classical
  let B := frameRim g z
  have atB : g.block (B.f 0)=x.val := by simpa [B,frameRim,CubicTrap.PentEscape.listing] using whereZ
  by_contra! all
  have res := CubicTrap.PentagonFactor.ShieldPort.resident_degree g simple R root x B atB Finset.univ
    (fun i _ => all _ ((CubicTrap.PentagonFactor.rim_blocks g B i).trans atB))
  have five : (Finset.univ : Finset (Fin 5)).card=5 := by decide
  omega

end CubicTrap.PentagonFactor.CycleFlow
#print axioms CubicTrap.PentagonFactor.CycleFlow.rank_six_hexagon_degrees
