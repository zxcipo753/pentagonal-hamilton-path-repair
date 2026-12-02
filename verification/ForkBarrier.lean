import ForkCardinality

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.reverseFailure from MinimumEndpointOrders
variable {p : ℕ}

/-- Holding just the two three-port patterns prevents both direct attachment
and closure. The claim concerns the tested order itself. -/
theorem fork_no_goal (r : ZMod p) {h : Vertex p} {L R : EndSwitch (frame r)}
    (targets : ∀l b, adj r (forkTip L l) h=false ∧ adj r (forkTip R b) h=false ∧
      adj r (forkTip L l) (forkTip R b)=false) {T} (ends : ForkEnds L R T) :
    (∀ z,IsEnd T z → adj r z h=false) ∧
    ∀ a z,T.head?=some a → T.getLast?=some z → adj r a z=false := by
  obtain ⟨l,b,ends⟩:=ends
  obtain ⟨left,right,across⟩:=targets l b
  rcases ends with ⟨first,last⟩|⟨first,last⟩
  · constructor
    · rintro z (hz|hz)
      · exact Option.some.inj (first.symm.trans hz) ▸ left
      · exact Option.some.inj (last.symm.trans hz) ▸ right
    · rintro a z ha hz
      exact Option.some.inj (first.symm.trans ha) ▸ Option.some.inj (last.symm.trans hz) ▸ across
  · constructor
    · rintro z (hz|hz)
      · exact Option.some.inj (first.symm.trans hz) ▸ right
      · exact Option.some.inj (last.symm.trans hz) ▸ left
    · rintro a z ha hz
      rw [←Option.some.inj (first.symm.trans ha),←Option.some.inj (last.symm.trans hz)]
      exact Bool.eq_false_iff.mpr (fun edge=>Bool.false_ne_true (across.symm.trans ((frame r).symm _ _ edge)))

/-- At a reachable minimum in a rotation-trapped component, even an
arbitrarily large simultaneous replacement of rim edges, followed by free
end rotations, cannot expose the hole while the matching signature is kept
at the exchange. The post-exchange rotations have no restrictions. -/
theorem minimum_matching_barrier [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : EdgeChain (adj r) P)
    (span : ∀v,v∈P ↔ v≠h) (fail : ¬RotationExposure (adj r) P h) :
    ∃ Q,Reach (adj r) P Q ∧ (∀ U,Reach (adj r) Q U → matchCount (mate r) Q≤matchCount (mate r) U) ∧
      ∀ T,SignatureOrder r h Q T → ¬RotationExposure (adj r) T h := by
  obtain ⟨Q,L,R,reach,hm,ls,rs,apart,rn,ln,lf,rf,_,_⟩:=minimum_port_forks r ord h nd leg span fail
  have pm:=reach_perm reach
  have simple:=pm.nodup_iff.mpr nd
  have sep:=minimum_switch_intervals simple L R ls rs (fun e=>apart (congrArg Prod.fst e)) hm
  obtain ⟨C,corner,complete⟩:=four_signature_orders r h simple (reach_path (frame r).symm leg reach)
    (fun v=>pm.mem_iff.trans (span v)) L R ls rs sep apart ln rn lf rf
  refine ⟨Q,reach,hm,?_⟩
  intro T valid
  have loses (l b) : ¬RotationExposure (adj r) (C l b) h :=
    fun win=>fail (win.prepend (tailReach reach (corner l b).1.reach))
  obtain ⟨l,b,rfl|rfl⟩:=(complete T).mp valid
  · exact loses l b
  · exact CubicTrap.HaarPentagon.reverseFailure (loses l b)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.minimum_matching_barrier
