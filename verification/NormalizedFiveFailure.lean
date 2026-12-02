import FourGateTargets
import ArmFive

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open CubicTrap.HaarPentagon
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem finish_after (g : Frame α ι e) {P V : List α} {h : α} {n : ℕ}
    (r : UpToReverse e P V) (ok : GateFinish g V h n) : TwoExchangeExposure e P h := by
  obtain ⟨Q,pm,cost,lg,_,_,_,T,z,run,tip,hit⟩ := ok
  have exp : RotationExposure e Q h := ⟨T,z,run.reach,.inr tip,hit⟩
  rcases r with pre|pre
  · exact ⟨V,Q,pre,pm,cost,lg,exp⟩
  · exact ⟨V.reverse,Q,pre,(List.reverse_perm _).trans pm,by simpa only [AtMost,reverse_edges] using cost,lg,exp⟩

/-- Any full-rule failure of a normalized path has a single protected
ordering with a saturated tail block at which every eligible crossing
misses the four target vertices. -/
theorem failed_normalized_avoids_targets [Finite ι] (G : SimpleGraph α) (g : Frame α ι e)
    (simple : g.simplePorts) (rep : ∀ x y, e x y=true ↔ G.Adj x y) (B : Rim e g.mate)
    {P : List α} {h : α} (nd : P.Nodup) (lg : EdgeChain e P) (sup : ∀v,v∈P ↔ v≠h)
    (hole : g.mate (B.f 1)=h) (norm : ThroughMate g B P)
    (fail : ¬HoleSubdivision.HoleGraph.ExchangeRepair G h 2 P) :
    ∃ (K S Q : List α) (z : α) (k a b c : Port),
      (Q=(K++farArc B)++S ∨ Q=((K++farArc B)++S).reverse) ∧
      GuardedTurns e (fun T => ¬Uses T (B.f 4) (g.mate (B.f 4))) P Q ∧
      K.getLast?=some (g.mate (B.f 3)) ∧ S.head?=some (B.f 2) ∧ S.getLast?=some z ∧
      g.block z≠g.block (B.f 2) ∧ [k,a,b,c,0].Nodup ∧
      let C := frameRim g z
      HasPairing g C S k a b c 0 ∧ (∀i, Uses S (C.f i) (g.mate (C.f i))) ∧
      (∀t, exitMask k (a,b) (c,0) t=true →
        ¬(RingNear g h (g.mate (C.f t)) ∨ RingNear g (g.mate (B.f 3)) (g.mate (C.f t)))) := by
  classical
  obtain ⟨_,_,_,K,S,Q,_,_,_,_,_,_,kl,sh,_,eqQ,path,stuck,inside,away,_⟩ :=
    full_failure_arm G g simple rep B nd lg sup hole norm fail
  let pre := K++farArc B
  have real : UpToReverse e P (pre++S) := eqQ.elim (fun eqv => .inl (eqv ▸ path.reach))
    (fun eqv => .inr (eqv ▸ path.reach))
  have regular : (pre++S).Nodup ∧ EdgeChain e (pre++S) ∧ (pre++S).Perm P := by
    rcases real with r|r
    · exact ⟨(reach_perm r).nodup_iff.mpr nd,reach_path g.symm lg r,reach_perm r⟩
    · exact ⟨List.nodup_reverse.mp ((reach_perm r).nodup_iff.mpr nd),
        (List.chain'_reverse.mp (reach_path g.symm lg r)).imp (fun _ _ h => g.symm _ _ h),
        (List.reverse_perm _).symm.trans (reach_perm r)⟩
  obtain ⟨U,z,run,last,_,all⟩ := rooted_saturated_block g sh (List.nodup_append.mp regular.1).2.1
    (List.chain'_append.mp regular.2.1).2.1 stuck (fun c h => (away c h).1)
  have zb := (away (g.block z) ⟨U,z,run,last,rfl⟩).1
  let cut := withoutEdge e (B.f 4) (g.mate (B.f 4))
  have miss : B.f 4∉S := fun mem => (by decide : (4:Fin 5)≠2) ((inside 4).mp mem)
  have restricted : Rooted cut S U := run.change_relation (fun z hz x hx ed =>
    withoutEdge_external e [B.f 4] (by simp) z (by simpa using (fun eqv => miss (eqv ▸ hz) : z≠B.f 4))
      x (by simpa using (fun eqv => miss (eqv ▸ hx) : x≠B.f 4)) ed)
  have next := (rooted_prefix pre restricted).reach
  have st : ¬Uses Q (B.f 4) (g.mate (B.f 4)) := by
    cases path with
    | refl => exact fun u => (by decide : MateForms.external false true 4≠true) ((norm.2.2 4).mp u)
    | tail _ step => exact step.2
  have shielded : ∃ R, (R=pre++U ∨ R=(pre++U).reverse) ∧
      GuardedTurns e (fun T => ¬Uses T (B.f 4) (g.mate (B.f 4))) P R := by
    rcases eqQ with eqv|eqv <;> subst Q
    · exact ⟨_,.inl rfl,path.trans (shielded_trace st next)⟩
    · exact ⟨_,.inr rfl,path.trans (shielded_trace st (CubicTrap.PentagonFactor.flip_reach next))⟩
  obtain ⟨R,how,trace⟩ := shielded
  have reached : UpToReverse e P (pre++U) := how.elim (fun v => .inl (v ▸ trace.reach)) (fun v => .inr (v ▸ trace.reach))
  have rt := (rooted_prefix pre run).reach
  have pm := (reach_perm rt).trans regular.2.2
  have zh : (frameRim g z).f 0=z := by
    simp [frameRim,CubicTrap.PentEscape.listing]
  obtain ⟨k,a,b,c,nod,shape,_,_,near,pivot⟩ := four_target_repair g B (frameRim g z) K U hole kl
    (run.head.trans sh) (pm.nodup_iff.mpr nd) (reach_path g.symm regular.2.1 rt)
    (fun mem => (sup h).mp (pm.mem_iff.mp (List.mem_append_right pre mem)) rfl) (last.trans (congrArg some zh.symm)) all
  refine ⟨K,U,R,z,k,a,b,c,how,trace,kl,run.head.trans sh,last,zb,nod,shape,all,?_⟩
  intro t eligible contact
  have block {n : ℕ} (ok : GateFinish g (pre++U) h n) := fail
    (TwoExchangeExposure.full G h rep nd sup (finish_after g reached ok))
  exact contact.elim (fun hit => block (near t eligible hit)) (fun hit => block (pivot t eligible hit))

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.failed_normalized_avoids_targets
