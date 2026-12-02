import ProtectedArm
import OuterArm
import AdverseShape

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
open private flip_reach from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- The trapped arm and its placement in a protected rotation of the
prescribed path; reversal is allowed only in reading the two orderings. -/
def TrappedArm (g : Frame α ι e) (B : Rim e g.mate) (P : List α) : Prop :=
  ∃ O L F K S Q : List α, (O=P ∨ O=P.reverse) ∧ O=L++farArc B++F ∧
    L.getLast?=some (g.mate (B.f 3)) ∧ F.head?=some (B.f 2) ∧ 2≤F.length ∧
    K <:+ L ∧ K.getLast?=some (g.mate (B.f 3)) ∧ S.head?=some (B.f 2) ∧
    (∀v∈F,v∈S) ∧ (Q=K++farArc B++S ∨ Q=(K++farArc B++S).reverse) ∧
    GuardedTurns e (fun T => ¬Uses T (B.f 4) (g.mate (B.f 4))) P Q ∧
    ¬CanGrowRight e S ∧ (∀i,B.f i∈S ↔ i=2) ∧
    (∀c∈g.tipBlocks S,c≠g.block (B.f 2) ∧ FourIn g S c) ∧
    (∃i, ∃w : (g.quotientGraph.induce (g.tipBlocks S)).Walk i i,w.IsCycle) ∧
    4*Nat.card (g.tipBlocks S)+2≤S.length ∧ 4*g.quotientGraph.girth+2≤S.length

theorem normal_arm_alternative [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) {P : List α} {h : α} (nd : P.Nodup)
    (lg : EdgeChain e P) (sup : ∀v,v∈P ↔ v≠h) (hole : g.mate (B.f 1)=h)
    (norm : ThroughMate g B P) : TerminalRepair e P h ∨ TrappedArm g B P := by
  classical
  let a := B.f 4
  let c := g.mate a
  let k := withoutEdge e a c
  have shield : ¬Uses P a c := fun u =>
    (by decide : MateForms.external false true 4≠true) ((norm.2.2 4).mp u)
  obtain ⟨O,L,F,orient,shape,ld,fr,fn⟩ := normal_split g B nd norm
  have pm : O.Perm P := orient.elim (fun eqv => eqv ▸ .refl _) (fun eqv => eqv ▸ List.reverse_perm _)
  have leg : EdgeChain e O := by
    rcases orient with rfl|rfl
    · exact lg
    · exact List.chain'_reverse.mpr (lg.imp (fun _ _ t => g.symm _ _ t))
  have su (v) := pm.mem_iff.trans (sup v)
  have al := withoutEdge_external (b:=c) e (farArc B) (a:=a) (by simp [a,farArc])
  rcases arc_descent_or_repair g B simple k al (fun _ _ ed => withoutEdge_le _ _ _ ed)
    L F hole ld fr fn (shape ▸ (pm.nodup_iff.mpr nd)) (shape ▸ leg) (shape ▸ su) with ok|fail
  · left
    rw [←shape] at ok
    rcases orient with rfl|rfl
    · exact ok
    · exact TerminalRepair.flip g.symm ok
  · obtain ⟨K,S,sk,kl,sh,inc,run,stuck,data⟩ := fail
    right
    have up : UpToReverse k P (K++farArc B++S) := by
      rw [←shape] at run
      rcases orient with rfl|rfl
      · exact run
      · rcases run with u|u
        · exact .inr (by simpa using flip_reach u)
        · exact .inl (by simpa using flip_reach u)
    obtain ⟨Q,eqQ,reach⟩ : ∃Q, (Q=K++farArc B++S ∨ Q=(K++farArc B++S).reverse) ∧ Reach k P Q :=
      up.elim (fun r => ⟨_,.inl rfl,r⟩) (fun r => ⟨_,.inr rfl,r⟩)
    exact ⟨O,L,F,K,S,Q,orient,shape,ld,fr,fn,sk,kl,sh,inc,eqQ,shielded_trace shield reach,stuck,data⟩

/-- A failure even with arbitrary rotations after the exchange forces
the trapped arm in the original vertex-labelled graph. -/
theorem full_failure_arm [Finite ι] (G : SimpleGraph α) (g : Frame α ι e) (simple : g.simplePorts)
    (rep : ∀x y, e x y=true ↔ G.Adj x y) (B : Rim e g.mate) {P : List α} {h : α}
    (nd : P.Nodup) (lg : EdgeChain e P) (sup : ∀v,v∈P ↔ v≠h)
    (hole : g.mate (B.f 1)=h) (norm : ThroughMate g B P)
    (fail : ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P) : TrappedArm g B P := by
  apply (normal_arm_alternative g simple B nd lg sup hole norm).resolve_left
  rintro ⟨A,T,pre,perm,cost,legal,z,ends,edge⟩
  exact fail (TwoExchangeExposure.full G h rep nd sup
    ⟨A,T,pre,perm,cost,legal,T,z,.start,ends,edge⟩)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.normal_arm_alternative
#print axioms CubicTrap.PentagonFactor.full_failure_arm
