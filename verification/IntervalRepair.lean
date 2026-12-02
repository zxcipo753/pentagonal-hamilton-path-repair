import OrientedPortTransfer
import AdverseStrictTail

namespace CubicTrap.PentagonFactor.ShieldPort
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- A discrepancy in the order of an intact ordinary pentagon repairs an
adverse path under the full protocol. Any two-ended rotation preparation
may precede the normalized order. -/
theorem adverse_interval_order_repairs [DecidableEq α] [Finite ι] (G : SimpleGraph α)
    (g : Frame α ι e) (simple : g.simplePorts) (rep : ∀x y,e x y=true ↔ G.Adj x y)
    (H D : Rim e g.mate) {h : α} {i : Fin 5} (center : g.mate (H.f 0)=h)
    (far : i=2 ∨ i=3) (outer : g.mate (H.f i)=D.f 2) (K R : List α)
    (head : K.head?=some (D.f 0)) (last : K.getLast?=some (D.f 1)) (nz : R≠[]) :
    let P := K++D.f 2::D.f 3::D.f 4::R
    let T := D.f 4::R
    let S := shieldBlocks g (H.f i) T
    P.Nodup → EdgeChain e P → (∀x,x∈P ↔ x≠h) → ¬Uses P (H.f i) (g.mate (H.f i)) →
    ∀ (input Q : List α), Reach (HoleSubdivision.HoleGraph.edge G) input P →
      ShieldRoot g (H.f i) T Q → ∀ (B : Rim e g.mate) (L J : List α) (j : Fin 3) (v : α),
      g.block (B.f 0)≠g.block (H.f i) → Q=L++B.f 0::B.f 1::B.f 2::B.f 3::B.f 4::J →
      Q.getLast?=some (g.mate (interior B j)) → g.block v=g.block (B.f 0) →
      (∀w∈S,g.quotientGraph.Adj (g.block (B.f 0)) w →
        w=g.block (g.mate (interior B j)) ∨ w=g.block (g.mate v)) →
      interior B (j+1)≠v → HoleSubdivision.HoleGraph.ExchangeRepair G h 2 input := by
  intro P T S nd law span safe input Q pre run B L J j v off form tip side pair wrong
  have repair : HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P := by
    by_contra bad
    obtain ⟨stuck,_⟩ := adverse_tail_core G g simple rep H D center far outer K R head last nz nd law span safe bad
    have seq : (K++[D.f 2,D.f 3])++T=P := by simp [P,T]
    have tn := (List.nodup_append.mp (seq.symm ▸ nd)).2.1
    have tl := (List.chain'_append.mp (seq.symm ▸ law)).2.1
    have absent : g.mate (H.f i)∉T := by
      rw [outer]
      exact (List.nodup_append.mp (seq.symm ▸ nd)).2.2 (by simp)
    exact wrong (oriented_interval_other_side g simple B tn tl absent stuck run off L J form j tip side pair)
  obtain ⟨a,b,ra,perm,cost,leg,after⟩ := repair
  exact ⟨a,b,tailReach pre ra,perm,cost,leg,after⟩

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.adverse_interval_order_repairs
