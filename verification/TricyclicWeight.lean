import AdverseWeightGeneral

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- The strict tail has at most five units of degree excess at cycle rank
three. Each ordinary attained endpoint block spends at least one unit,
and every ordinary nonsparse or punctured endpoint block spends two. -/
theorem adverse_weight_budget [DecidableEq α] [DecidableEq ι] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let O := tailOccupancy g R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀v,v∈P ↔ v≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P →
    Nat.card (g.quotientGraph.induce O).edgeSet≤Nat.card O+2 →
      S⊆O ∧ ∃W : ι→ℕ,(∀C : Finset ι, ∑ b ∈ C,W b≤5) ∧
        (∀v : O,W v.val+2=((g.quotientGraph.induce O).neighborSet v).ncard+
            (if v.val=g.block (g.mate (D.f 4)) then 1 else 0)) ∧
        (∀b∈S,b≠g.block (H.f i) → 1≤W b) ∧
        (∀b∈S,b≠g.block (H.f i) → ¬SparseTerminal g (H.f i) T (D.f 4) b → 2≤W b) :=
  adverse_weight_budget_general 2 G g simple rep H D center far outer K R head last nz

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_weight_budget
