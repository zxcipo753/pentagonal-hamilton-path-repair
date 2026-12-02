import PartnerBlockSplice
import FourTargetBlocks
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open CubicTrap.HaarPentagon
variable {α ι : Type} {e : α → α → Bool}

/-- The two arms may first be rotated independently. Once the donor tip
enters its root's partner block on the other side, the exchange itself
also avoids the protected edge and directly exposes the middle vertex. -/
theorem protected_partner_return [DecidableEq α] (g : Frame α ι e) (L R U V : List α)
    {x u p f : α} (lu : L.head?=some u) (pt : U.getLast?=some p)
    (donor : Rooted (withoutEdge e f (g.mate f)) L U)
    (recipient : Rooted (withoutEdge e f (g.mate f)) R V)
    (vis : g.block p=g.block (g.mate u)) (onRight : g.mate u∈R)
    (other : R.head?≠some (g.mate u)) (distinct : s(f,g.mate f)≠s(u,g.mate u))
    (nd : (L.reverse++(x::R)).Nodup) (lg : EdgeChain e (L.reverse++(x::R)))
    (safe : ¬Uses (L.reverse++(x::R)) f (g.mate f)) :
    let T:=U.reverse++(x::V)
    GuardedTurns e (fun z => ¬Uses z f (g.mate f)) (L.reverse++(x::R)) T ∧
      ∃Q, T.Perm Q ∧ AtMost 2 T Q ∧ Q.head?=some x ∧ EdgeChain e Q ∧ ¬Uses Q f (g.mate f) := by
  dsimp only
  have both : Reach (withoutEdge e f (g.mate f)) (L.reverse++(x::R)) (U.reverse++(x::V)) := by
    simpa only [List.append_assoc,List.singleton_append] using join_rooted_arms L [x] R U V donor recipient
  have guard := shielded_trace safe both
  have real := guard.reach
  have finalSafe : ¬Uses (U.reverse++(x::V)) f (g.mate f) := by
    generalize target : U.reverse++(x::V)=dest at guard ⊢
    cases guard with
    | refl => exact safe
    | tail _ step => exact step.2
  exact ⟨guard,partner_block_splice g U V (donor.head.trans lu) pt vis ((reach_perm recipient.reach).mem_iff.mpr onRight)
    (fun eqv => other (recipient.head.symm.trans eqv)) ((reach_perm real).nodup_iff.mpr nd) (reach_path g.symm lg real)
    distinct finalSafe⟩

/-- In the prescribed B₀,B₁,B₂ seam this extra block is the block of
the matching partner of B₀. A protected root-fixed return of the B₀
arm repairs without any requirement on the exterior pairing at that block. -/
theorem normalized_partner_return [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate)
    (L R : List α) {h : α} (hole : g.mate (B.f 1)=h) (startL : L.head?=some (B.f 0))
    (startR : R.head?=some (B.f 2)) (cross : g.mate (B.f 0)∈R)
    (nd : (L.reverse++(B.f 1::R)).Nodup) (lg : EdgeChain e (L.reverse++(B.f 1::R)))
    (safe : ¬Uses (L.reverse++(B.f 1::R)) (B.f 4) (g.mate (B.f 4)))
    (hit : ∃U z, Rooted (withoutEdge e (B.f 4) (g.mate (B.f 4))) L U ∧ U.getLast?=some z ∧
      g.block z=g.block (g.mate (B.f 0))) :
    ∃T Q, GuardedTurns e (fun z => ¬Uses z (B.f 4) (g.mate (B.f 4))) (L.reverse++(B.f 1::R)) T ∧
      T.Perm Q ∧ AtMost 2 T Q ∧ EdgeChain e Q ∧ ¬Uses Q (B.f 4) (g.mate (B.f 4)) ∧
      Q.head?=some (B.f 1) ∧ e (B.f 1) h=true := by
  obtain ⟨U,z,run,tip,bl⟩ := hit
  have diff : s(B.f 4,g.mate (B.f 4))≠s(B.f 0,g.mate (B.f 0)) := by
    intro bad
    rcases Sym2.eq_iff.mp bad with d|d
    · exact (by decide : (4:Fin 5)≠0) (B.f.injective d.1)
    · exact B.external 4 0 d.2
  obtain ⟨r,Q,pm,cost,hd,leg,guard⟩ := protected_partner_return g L R U R startL tip run .refl bl cross
    (fun eqv => B.external 0 2 (Option.some.inj (eqv.symm.trans startR))) diff nd lg safe
  exact ⟨_,Q,r,pm,cost,leg,guard,hd,hole ▸ (B.adj 1 _).mpr (.inr (.inr rfl))⟩
/-- On any path in a putative full-rule counterexample's protected component,
the arm facing a crossing root-mate cannot reach that partner's block by
rooted protected rotations. This applies at every neighbour x of the hole. -/
theorem failure_excludes_partner_block [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    {P L R U : List α} {x h u p f : α} (rep : ∀ i j,e i j=true ↔ G.Adj i j)
    (nd : P.Nodup) (legal : EdgeChain e P) (span : ∀v,v∈P ↔ v≠h)
    (fail : ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P)
    (arrived : Reach e P (L.reverse++(x::R))) (safe : ¬Uses (L.reverse++(x::R)) f (g.mate f))
    (sees : e x h=true) (lu : L.head?=some u) (cross : g.mate u∈R)
    (other : R.head?≠some (g.mate u)) (distinct : s(f,g.mate f)≠s(u,g.mate u))
    (run : Rooted (withoutEdge e f (g.mate f)) L U) (endpt : U.getLast?=some p) :
    g.block p≠g.block (g.mate u) := by
  intro vis
  obtain ⟨trace,Q,perm,cost,hd,lg,_⟩ := protected_partner_return g L R U R lu endpt run .refl
    vis cross other distinct ((reach_perm arrived).nodup_iff.mpr nd) (reach_path g.symm legal arrived) safe
  exact fail (TwoExchangeExposure.full G h rep nd span ⟨_,Q,tailReach arrived trace.reach,perm,cost,lg,
    Q,x,.start,.inl hd,sees⟩)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_partner_return
#print axioms CubicTrap.PentagonFactor.normalized_partner_return
#print axioms CubicTrap.PentagonFactor.failure_excludes_partner_block

namespace CubicTrap.HaarPentagon
/-- In the dihedrant the insertion block sits in the opposite side of
the bipartition from all four two-step matching-exit blocks. -/
theorem insertion_block_distinct {p : Nat} [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5)
    (B : Block p) (i : Fin 5) (rev : Bool) :
    let l := portNumber i rev
    let H := cross r B (l 1)
    let D := cross r B (l 3)
    [cross r B (l 0),cross r H (l 0),cross r H (l 2),cross r D (l 2),cross r D (l 4)].Nodup := by
  dsimp only
  apply List.nodup_cons.mpr
  refine ⟨?_,four_target_blocks r ord B i rev⟩
  have other (j k l : Fin 5) : cross r B j≠cross r (cross r B k) l := by
    intro eqv
    have side := congrArg Prod.fst eqv
    cases B.1 <;> simp_all [cross]
  simp [other]
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.insertion_block_distinct
