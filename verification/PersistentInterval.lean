import FirstLossRepair

namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.SaturatedRouting.run_move from OrderCycle
variable {α ι : Type} {e : α → α → Bool}

/-- A run at the end opposite the fixed port, with arbitrary edge guards
and without a saturation requirement. -/
def FreeOpposite (e : α → α → Bool) (G : List α → Prop) :=
  Relation.ReflTransGen (fun P Q : List α => Q.reverse∈rightMoves e P.reverse ∧ G Q)

private theorem earlier {h : α} {A P : List α} (r : Reach e A P)
    (ok : TwoExchangeExposure e P h) : TwoExchangeExposure e A h := by
  obtain ⟨U,V,pre,pm,cost,leg,out⟩ := ok
  exact ⟨U,V,tailReach r pre,pm,cost,leg,out⟩

/-- If the complete repair rule fails at a saturated hole target, saturation
and membership in the same short bad interval hold on the entire opposite-end
component, even when departures from saturation are freely allowed. -/
theorem persistent_interval (g : Frame α ι e) (B : Rim e g.mate) (G : List α → Prop)
    {P : List α} {i : Fin 8} {t : Port} {h : α} (nd : P.Nodup) (lg : EdgeChain e P)
    (tip : P.getLast?=some (B.f 0)) (sat : ∀j, Uses P (B.f j) (g.mate (B.f j)))
    (start : portOrder B P=portWord i) (off : h∉P) (near : e (g.mate (B.f t)) h=true) :
    TwoExchangeExposure e P h ∨
      ∀Q, FreeOpposite e G P Q →
        (∀j, Uses Q (B.f j) (g.mate (B.f j))) ∧ ∃k∈badInterval i t, portOrder B Q=portWord k := by
  classical
  by_cases repair : TwoExchangeExposure e P h
  · exact .inl repair
  right
  have trapped {Q} (r : FreeOpposite e G P Q) :
      OppositeRun g B G P Q ∧ ∀j,Uses Q (B.f j) (g.mate (B.f j)) := by
    induction r with
    | refl => exact ⟨.refl,sat⟩
    | @tail U V _ step ih =>
      obtain ⟨run,full⟩ := ih
      obtain ⟨ru,last⟩ := CubicTrap.PentagonFactor.SaturatedRouting.run_move run
      have rv : Reach e U V := by simpa only [List.reverse_reverse] using Reach.left Reach.start step.1
      have now (j : Port) : Uses V (B.f j) (g.mate (B.f j)) := by
        by_contra lost
        obtain ⟨D,F,T,before,pm,cost,leg,after,tipT,_⟩ := first_loss_repair g B ((reach_perm ru).nodup_iff.mpr nd)
          (reach_path g.symm lg ru) (last.trans tip) full step.1 lost (fun mem => off ((reach_perm ru).mem_iff.mp mem)) near
        exact repair ⟨D,F,tailReach ru (tailReach rv before),pm,cost,leg,T,_,after,tipT,near⟩
      exact ⟨run.tail ⟨step.1,now,step.2⟩,now⟩
  rcases opposite_exit_or_interval g B G nd lg tip sat start t with good|bad
  · obtain ⟨Q,_,q,_,_,acc⟩ := good
    exact (repair (earlier (CubicTrap.PentagonFactor.SaturatedRouting.run_move q).1 (acc.finish g near))).elim
  · intro Q r
    obtain ⟨q,full⟩ := trapped r
    exact ⟨full,bad Q q⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.persistent_interval
