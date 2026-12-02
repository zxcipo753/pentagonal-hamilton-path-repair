import FivePortClosure

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating PentEscape PentagonFactor PortApproach MeetingRoutes
open private CubicTrap.HaarPentagon.Least CubicTrap.HaarPentagon.least_order
  CubicTrap.HaarPentagon.flipLeast CubicTrap.HaarPentagon.reverseFailure
  CubicTrap.HaarPentagon.minimum_avoids_puncture CubicTrap.HaarPentagon.minimum_ends_apart
  from MinimumEndpointOrders
open private CubicTrap.Alternating.edge_in_word from FrontPivot
open private CubicTrap.PentagonFactor.impossible_end from PentSaturation
open private CubicTrap.PentagonFactor.PortApproach.turned CubicTrap.PentagonFactor.PortApproach.right_form from TerminalSwitches
open private CubicTrap.RootMoves.split_unique from PentRootMoves
variable {p : Nat} [Fact p.Prime]

/-- A minimum of the matching-edge count has an unused matching edge at
each tip, provided its rotation component does not extend to the hole. -/
private theorem minimum_last_unmatched (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {Q : List (Vertex p)} {x z : Vertex p} (nd : Q.Nodup) (law : EdgeChain (adj r) Q)
    (span : ∀v,v∈Q ↔ v≠h) (fail : ¬RotationExposure (adj r) Q h) (minimal : CubicTrap.HaarPentagon.Least r Q)
    (head : Q.head?=some x) (last : Q.getLast?=some z) : ¬Uses Q z (mate r z) := by
  let B:=ringAt r z
  have away := CubicTrap.HaarPentagon.minimum_avoids_puncture r h nd law span fail minimal last
  have apart := CubicTrap.HaarPentagon.minimum_ends_apart r ord h nd law span fail minimal head last
  have covered (j : Fin 5) : B.f j∈Q := (span _).mpr (fun eqv => away (show (B.f j).1=h.1 from congrArg Prod.fst eqv))
  have front (j : Fin 5) : Q.head?≠some (B.f j) :=
    fun bad=>apart (show x.1=(B.f j).1 from congrArg Prod.fst (Option.some.inj (head.symm.trans bad)))
  have back : Q.getLast?=some (B.f 0) := (ringAt_zero r z).symm ▸ last
  rcases terminal_matching_descent (frame r) (simple_ports r ord) B nd law covered front back with normal|loss
  · obtain ⟨A,s,shape,_,_,word⟩ := normal
    have lastGap : s.x=none := by
      have test : (mask s).x=false := by
        simp only [terminalRimOrder,Bool.and_eq_true,Bool.not_eq_true'] at word
        exact word.1.2
      change s.x.isSome=false at test
      cases e : s.x <;> simp_all
    let pref := A++([B.f s.a] ++ form B.f (mate r) s.a s.b s.u ++ [B.f s.b] ++
      form B.f (mate r) s.b s.c s.v ++ [B.f s.c] ++ form B.f (mate r) s.c s.d s.w)
    have sh : Q=pref++B.f s.d::[B.f s.z] := by simpa [pref,expr,lastGap,List.append_assoc] using shape
    have zq : z=B.f s.z := by rw [sh] at last; simpa using (Option.some.inj (last.symm.trans (by simp)))
    have used : Uses Q z (B.f s.d) := by
      rw [sh,zq]
      apply uses_symm
      exact CubicTrap.Alternating.edge_in_word pref _ _ []
    intro matchEdge
    exact CubicTrap.PentagonFactor.impossible_end nd (by rw [zq]; exact B.external _ _) matchEdge used (.inr last)
  · obtain ⟨_,_,U,step,bound⟩:=loss
    have low:=minimal _ step.rotations.reach
    change matchCount (mate r) U+1=matchCount (mate r) Q at bound
    omega

omit [Fact p.Prime] in
/-- Transport the two independent terminal choices along matching-neutral
turns. Keeping track of the count makes every resulting order another
minimum in the component. -/
private theorem neutral_choices {r : ZMod p} {Q : List (Vertex p)} (nd : Q.Nodup)
    (L R : EndSwitch (frame r)) (left : Q=L.cap++L.pivot::L.rest)
    (right : Q.reverse=R.cap++R.pivot::R.rest) (J : List (Vertex p))
    (split : L.rest=J++R.pivot::R.cap.reverse) (l b : Bool) :
    ∃U, Reach (adj r) Q U ∧ matchCount (mate r) U=matchCount (mate r) Q ∧
      U.head?=some (if l then L.other else L.tip) ∧ U.getLast?=some (if b then R.other else R.tip) := by
  let X := if l then L.cap.reverse else L.cap
  let V := X++L.pivot::L.rest
  have run : Reach (adj r) Q V ∧ matchCount (mate r) V=matchCount (mate r) Q := by
    cases l
    · have same : V=Q := by simp [V,X,←left]
      rw [same]
      exact ⟨.start,rfl⟩
    · have turn:=CubicTrap.PentagonFactor.PortApproach.turned L left
      exact ⟨turn.1.reach,turn.2⟩
  have first : X.head?=some (if l then L.other else L.tip) := by cases l <;> simp [X,L.first,L.alternate]
  have front : V.head?=some (if l then L.other else L.tip) := by simp [V,List.head?_append,first]
  have full : Q=(L.cap++L.pivot::J)++R.pivot::R.cap.reverse := by rw [left,split]; simp
  have pre := (CubicTrap.RootMoves.split_unique (full ▸ nd) (full.symm.trans
    (CubicTrap.PentagonFactor.PortApproach.right_form R right))).1
  have mark : (L.cap++L.pivot::J).getLast?=some (mate r R.pivot) := by rw [pre]; simpa using R.enters
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at mark
  have ent : (X++L.pivot::J).reverse.head?=some (mate r R.pivot) := by
    rw [List.head?_reverse,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact mark
  let RR : EndSwitch (frame r) := { R with rest := (X++L.pivot::J).reverse, enters := ent }
  have vr : V.reverse=RR.cap++RR.pivot::RR.rest := by simp [V,split,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
  cases b
  · refine ⟨V,run.1,run.2,front,?_⟩
    simpa [RR,List.head?_append,R.first] using congrArg List.head? vr
  · let U := RR.cap.reverse++RR.pivot::RR.rest
    have turn:=CubicTrap.PentagonFactor.PortApproach.turned RR vr
    have after : Rotations (adj r) 1 V U.reverse := by simpa [U] using SwitchGeometry.reverse_run turn.1
    have count : matchCount (mate r) U.reverse=matchCount (mate r) V := by
      simpa only [←matching_card,matching_reverse] using turn.2
    have tail : U.head?=some R.other := by simp [U,RR,List.head?_append,R.alternate]
    have uf : U.reverse=(X++L.pivot::J)++R.pivot::R.cap := by
      simp [U,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
    refine ⟨U.reverse,tailReach run.1 after.reach,count.trans run.2,?_,by simpa using tail⟩
    simp [uf,List.head?_append,first]



omit [Fact p.Prime] in
/-- A pair of tips with unused matching edges in cyclic positions one and
three of a common destination pentagon guarantees a pure rotation exposure. -/
theorem common_destination_exposes (r : ZMod p) (B : Rim (adj r) (mate r)) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (law : EdgeChain (adj r) P)
    (span : ∀v,v∈P ↔ v≠h)
    (head : P.head?=some (mate r (B.f 1))) (last : P.getLast?=some (mate r (B.f 3)))
    (left : ¬Uses P (B.f 1) (mate r (B.f 1))) (right : ¬Uses P (B.f 3) (mate r (B.f 3))) :
    RotationExposure (adj r) P h := by
  have near (i : Fin 5) : adj r (mate r (B.f i)) (B.f i)=true :=
    (frame r).symm _ _ ((B.adj i _).mpr (.inr (.inr rfl)))
  by_cases h1 : B.f 1=h
  · exact ⟨P,_,.start,.inl head,h1 ▸ near 1⟩
  by_cases h3 : B.f 3=h
  · exact ⟨P,_,.start,.inr last,h3 ▸ near 3⟩
  obtain ⟨_,_,Q,x,z,turn,hx,hz,close⟩ := fellow_tip_partners_close (frame r) B nd law head last
    ((span _).mpr h1) ((span _).mpr h3) left right
  have seen : mate r h∈Q := (reach_perm turn.reach).mem_iff.mpr
    ((span _).mpr (fun same => (frame r).outside h (congrArg (frame r).block same)))
  obtain ⟨U,_,_,more,tip⟩ := closed_expose_bounded (reach_path (frame r).symm law turn.reach) hx hz
    ((frame r).symm _ _ close) seen
  exact ⟨U,mate r h,tailReach turn.reach more.reach,tip,(frame r).symm _ _ (((frame r).adj ..).mpr (.inl rfl))⟩

/-- At a rotation-trapped minimum, each of the four jointly attainable tip
pairs has unused matching edges. No destination pentagon contains their two
mates two ports apart. This applies to every prime parameter. -/
theorem minimum_rectangle_common_destinations (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (law : EdgeChain (adj r) P)
    (span : ∀v,v∈P ↔ v≠h) (fail : ¬RotationExposure (adj r) P h) :
    ∃ Q, ∃ L R : EndSwitch (frame r),
      Reach (adj r) P Q ∧ (∀U,Reach (adj r) Q U → matchCount (mate r) Q≤matchCount (mate r) U) ∧
      L.pivot.1≠R.pivot.1 ∧ L.other≠L.tip ∧ R.other≠R.tip ∧
      ∀ l b : Bool, let x:=if l then L.other else L.tip
                    let z:=if b then R.other else R.tip
                    ∃ U,Reach (adj r) Q U ∧ matchCount (mate r) U=matchCount (mate r) Q ∧
                    U.head?=some x ∧ U.getLast?=some z ∧
                    ¬Uses U x (mate r x) ∧ ¬Uses U z (mate r z) ∧
                    ∀ B : Rim (adj r) (mate r), ¬(x=mate r (B.f 1) ∧ z=mate r (B.f 3)) := by
  obtain ⟨Q,L,R,access,minimal,left,right,apart,_,_,neL,neR,⟨J,split⟩,_,_⟩ :=
    minimum_endpoint_rectangle r ord h nd law span fail
  have qp := reach_perm access
  refine ⟨Q,L,R,access,minimal,apart,neL,neR,?_⟩
  intro l b
  let x := if l then L.other else L.tip
  let z := if b then R.other else R.tip
  obtain ⟨U,trace,cnt,hd,tl⟩ := neutral_choices (qp.nodup_iff.mpr nd) L R left right J split l b
  have run := tailReach access trace
  have up := reach_perm run
  have ns := up.nodup_iff.mpr nd
  have legal := reach_path (frame r).symm law run
  have covers (v) : v∈U ↔ v≠h := up.mem_iff.trans (span v)
  have remains : ¬RotationExposure (adj r) U h := fun escape => fail (escape.prepend run)
  have least : CubicTrap.HaarPentagon.Least r U := fun V vt => cnt ▸ minimal V (tailReach trace vt)
  have ur : ¬Uses U z (mate r z) := minimum_last_unmatched r ord h ns legal covers remains least hd tl
  have ul : ¬Uses U x (mate r x) := by
    have rev := minimum_last_unmatched r ord h (List.nodup_reverse.mpr ns)
      (List.chain'_reverse.mpr (legal.imp (fun a b e=>(frame r).symm a b e)))
      (fun v => by simpa using covers v) (CubicTrap.HaarPentagon.reverseFailure remains)
      (CubicTrap.HaarPentagon.flipLeast least) (by simpa using tl) (by simpa using hd)
    simpa only [Uses,reverse_edges] using rev
  refine ⟨U,trace,cnt,hd,tl,ul,ur,?_⟩
  intro B both
  obtain ⟨ex,ez⟩ := both
  change x=mate r (B.f 1) at ex
  change z=mate r (B.f 3) at ez
  have xeq : mate r x=B.f 1 := (congrArg (mate r) ex).trans ((frame r).invol _)
  have zeq : mate r z=B.f 3 := (congrArg (mate r) ez).trans ((frame r).invol _)
  exact remains (common_destination_exposes r B h ns legal covers (hd.trans (congrArg some ex))
    (tl.trans (congrArg some ez)) (fun used=>ul (by rw [xeq,ex]; exact uses_symm used))
    (fun used=>ur (by rw [zeq,ez]; exact uses_symm used)))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.common_destination_exposes
#print axioms CubicTrap.HaarPentagon.minimum_rectangle_common_destinations
