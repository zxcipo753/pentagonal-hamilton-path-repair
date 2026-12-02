import TerminalSwitches
import HaarLocal

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation
variable {p : ℕ}

private def Least (r : ZMod p) (Q : List (Vertex p)) :=
  ∀U,Reach (adj r) Q U → matchCount (mate r) Q ≤ matchCount (mate r) U

private theorem least_order (r : ZMod p) (P : List (Vertex p)) :
    ∃Q, Reach (adj r) P Q ∧ Least r Q := by
  classical
  let property := fun n=>∃Q,Reach (adj r) P Q ∧ matchCount (mate r) Q=n
  have ex : ∃n,property n := ⟨_,P,.start,rfl⟩
  obtain ⟨Q,hQ,eqv⟩ := Nat.find_spec ex
  exact ⟨Q,hQ,fun U t=>eqv ▸ Nat.find_min' ex ⟨U,tailReach hQ t,rfl⟩⟩

private theorem flipLeast {r : ZMod p} {Q : List (Vertex p)} (hm : Least r Q) : Least r Q.reverse := by
  intro U step
  have rstep : Reach (adj r) Q U.reverse := by simpa using CubicTrap.PentagonFactor.flip_reach step
  simpa [←matching_card,matching_reverse] using hm _ rstep

private theorem reverseFailure {r : ZMod p} {Q : List (Vertex p)} {h : Vertex p}
    (fail : ¬RotationExposure (adj r) Q h) : ¬RotationExposure (adj r) Q.reverse h := by
  rintro ⟨U,z,step,touch,ed⟩
  refine fail ⟨U.reverse,z,by simpa using CubicTrap.PentagonFactor.flip_reach step,?_,ed⟩
  rcases touch with t|t
  · exact .inr (by simpa using t)
  · exact .inl (by simpa using t)

private theorem minimum_avoids_puncture (r : ZMod p) (h : Vertex p) {Q : List (Vertex p)}
    (nd : Q.Nodup) (leg : EdgeChain (adj r) Q) (support : ∀v,v∈Q ↔ v≠h)
    (fail : ¬RotationExposure (adj r) Q h) (hm : Least r Q) {z} (last : Q.getLast?=some z) :
    z.1≠h.1 := by
  intro row
  let g:=frame r
  let B:=ringAt r h
  have zero : B.f 0=h := ringAt_zero r h
  obtain ⟨k,rfl⟩:=coord_in_ring r row
  have noRoot (l : Fin 5) : Q.head?≠some (B.f l) := by
    intro hr
    apply fail
    rw [←zero]
    exact ends_in_puncture g B nd leg (path_long r h support) (fun v=>zero.symm ▸ support v) hr last
  have miss : B.f 0∉Q := fun m=>(support _).mp m zero
  have noGrow:=no_root_growth support fail
  have hit {u} (tip : Q.getLast?=some u) (ed : adj r u (B.f 0)=true) : False :=
    fail ⟨Q,u,.start,.inr tip,zero ▸ ed⟩
  have noLoss (C : Rim (adj r) (mate r)) (hk : Q.getLast?=some (C.f 2))
      (front : Q.head?≠some (C.f 1)) (hole : C.f 0∉Q) : False := by
    obtain ⟨_,U,_,cut,_,eqv,_⟩ := partial_block_transit g C nd leg hk front hole noGrow
    have low:=hm U (.right .start cut.move)
    change matchCount (mate r) Q=matchCount (mate r) U+1 at eqv
    omega
  fin_cases k
  · exact miss (List.mem_of_getLast? last)
  · exact hit last ((B.adj 1 _).mpr (.inl rfl))
  · exact noLoss B last (noRoot 1) miss
  · exact noLoss (rimMirror B) last (noRoot 4) miss
  · exact hit last ((B.adj 4 _).mpr (.inr (.inl rfl)))

/-- A normal terminal interval supplies the two actual rim ends of a
quiet switch. The pivot's incoming edge lies in the matching. -/
private theorem switch_of_normal (r : ZMod p) (B : Rim (adj r) (mate r))
    {P A : List (Vertex p)} {s : Layout (Gaps (Vertex p))}
    (shape : P=A++expr B.f (mate r) s) (entry : A.getLast?=some (mate r (B.f s.a)))
    (normal : terminalRimOrder (mask s)=true) :
    ∃S : EndSwitch (frame r), P.reverse=S.cap++S.pivot::S.rest ∧ S.tip=B.f s.z ∧
      S.pivot=B.f s.a ∧ S.other=B.f s.b ∧ S.other≠S.tip := by
  simp only [terminalRimOrder,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at normal
  have orientation:=normal.2
  have prop : ∀a b c d z : Fin 5,
      ((b=a+1 ∧ c=b+1) ∧ d=c+1) ∧ z=d+1 ∨ ((b=a-1 ∧ c=b-1) ∧ d=c-1) ∧ z=d-1 →
      near z a=true ∧ near b a=true ∧ b≠z := by decide
  obtain ⟨atip,_,diff⟩:=prop s.a s.b s.c s.d s.z orientation
  have clean : s.u=none := by
    have ok : (mask s).u=false := normal.1.1.1
    change s.u.isSome=false at ok
    cases hv : s.u
    · rfl
    · rw [hv] at ok; contradiction
  let T := B.f s.b::(form B.f (mate r) s.b s.c s.v ++ [B.f s.c] ++
      form B.f (mate r) s.c s.d s.w ++ [B.f s.d] ++ form B.f (mate r) s.d s.z s.x ++ [B.f s.z])
  have whole : expr B.f (mate r) s=B.f s.a::T := by simp [T,expr,clean,List.append_assoc]
  have tip : T.getLast?=some (B.f s.z) := by simp [T,List.getLast?_cons]
  have live : adj r (B.f s.z) (B.f s.a)=true := by
    rcases of_decide_eq_true atip with h|h
    · exact (B.adj ..).mpr (.inr (.inl (congrArg B.f h)))
    · exact (B.adj ..).mpr (.inl (congrArg B.f h))
  let S : EndSwitch (frame r) :=
    ⟨B.f s.z,B.f s.b,B.f s.a,T.reverse,A.reverse,by simpa using tip,
      by rw [List.getLast?_reverse]; rfl,by simpa using entry,live,B.external _ _,B.external _ _⟩
  refine ⟨S,?_,rfl,rfl,rfl,fun same=>diff (B.f.injective same)⟩
  simp [S,shape,whole,List.reverse_append,List.reverse_cons,List.append_assoc]

private theorem minimum_ends_apart [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {Q : List (Vertex p)} {x z : Vertex p} (nd : Q.Nodup) (leg : EdgeChain (adj r) Q)
    (support : ∀v,v∈Q ↔ v≠h) (fail : ¬RotationExposure (adj r) Q h) (hm : Least r Q)
    (head : Q.head?=some x) (last : Q.getLast?=some z) : x.1≠z.1 := by
  intro row
  let B:=ringAt r z
  have off:=minimum_avoids_puncture r h nd leg support fail hm last
  have cov (j : Fin 5) : B.f j∈Q := (support _).mpr (fun eqv=>off (show (B.f j).1=h.1 from congrArg Prod.fst eqv))
  obtain ⟨i,xi⟩:=coord_in_ring r row
  have front : Q.head?=some (B.f i) := xi ▸ head
  have back : Q.getLast?=some (B.f 0) := (ringAt_zero r z).symm ▸ last
  rcases one_turn_or_close (frame r) (simple_ports r ord) B nd leg cov front back with close|loss
  · let H:=ringAt r h
    have neq : H.f 1≠h := by
      intro eqv
      have bad:=H.f.injective (eqv.trans (ringAt_zero r h).symm)
      contradiction
    obtain ⟨V,n,_,trace,out⟩:=closed_expose_bounded leg front back ((frame r).symm _ _ close) ((support _).mpr neq)
    apply fail
    exact ⟨V,H.f 1,trace.reach,out,(ringAt_zero r h) ▸ (H.adj 1 _).mpr (.inl rfl)⟩
  · obtain ⟨U,step,n⟩:=loss
    have low:=hm _ step.reach
    change matchCount (mate r) U+1=matchCount (mate r) Q at n
    omega

private theorem endpoint_switch [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {Q : List (Vertex p)} {x z : Vertex p} (nd : Q.Nodup) (leg : EdgeChain (adj r) Q)
    (support : ∀v,v∈Q ↔ v≠h) (fail : ¬RotationExposure (adj r) Q h) (hm : Least r Q)
    (head : Q.head?=some x) (last : Q.getLast?=some z) :
    ∃S : EndSwitch (frame r), Q.reverse=S.cap++S.pivot::S.rest ∧ S.tip=z ∧
      S.pivot.1=z.1 ∧ S.other≠S.tip := by
  let B:=ringAt r z
  have off:=minimum_avoids_puncture r h nd leg support fail hm last
  have distinct:=minimum_ends_apart r ord h nd leg support fail hm head last
  have cov (j : Fin 5) : B.f j∈Q := (support _).mpr (fun eqv=>off (show (B.f j).1=h.1 from congrArg Prod.fst eqv))
  have front (j : Fin 5) : Q.head?≠some (B.f j) :=
    fun same=>distinct (show x.1=(B.f j).1 from congrArg Prod.fst (Option.some.inj (head.symm.trans same)))
  have back : Q.getLast?=some (B.f 0) := (ringAt_zero r z).symm ▸ last
  rcases terminal_matching_descent (frame r) (simple_ports r ord) B nd leg cov front back with norm|drop
  · obtain ⟨A,s,shape,hA,_,word⟩:=norm
    obtain ⟨S,form,tip,pivot,_,ne⟩:=switch_of_normal r B shape hA word
    have endQ : Q.getLast?=some (B.f s.z) := by
      rw [shape,List.getLast?_append_of_ne_nil _ (by intro eqv; have ht:=expr_last B.f (frame r).mate s; rw [eqv] at ht; cases ht)]
      exact expr_last ..
    exact ⟨S,form,tip.trans (Option.some.inj (endQ.symm.trans last)),pivot ▸ rfl,ne⟩
  · obtain ⟨n,_,U,step,loss⟩:=drop
    have low:=hm _ step.rotations.reach
    change matchCount (mate r) U+1=matchCount (mate r) Q at loss
    omega

/-- Four independently attainable pairs give four separate closing tests,
as well as direct adjacency tests at each of the four possible tips. -/
theorem endpoint_pair_obstructions (r : ZMod p) (h : Vertex p)
    {Q : List (Vertex p)} (leg : EdgeChain (adj r) Q) (support : ∀v,v∈Q ↔ v≠h)
    (fail : ¬RotationExposure (adj r) Q h) (x z : Vertex p)
    (tips : ∃V,Reach (adj r) Q V ∧ V.head?=some x ∧ V.getLast?=some z) :
    adj r x h=false ∧ adj r z h=false ∧ adj r x z=false := by
  obtain ⟨V,reach,head,last⟩:=tips
  refine ⟨Bool.eq_false_iff.mpr (fun hit=>fail ⟨V,x,reach,.inl head,hit⟩),
    Bool.eq_false_iff.mpr (fun hit=>fail ⟨V,z,reach,.inr last,hit⟩),Bool.eq_false_iff.mpr ?_⟩
  intro close
  let H:=ringAt r h
  have neq : H.f 1≠h := by
    intro eqv
    have bad:=H.f.injective (eqv.trans (ringAt_zero r h).symm)
    contradiction
  have cov := (reach_perm reach).mem_iff.mpr ((support _).mpr neq)
  obtain ⟨T,n,_,turns,endpt⟩:=closed_expose_bounded (reach_path (frame r).symm leg reach)
    head last ((frame r).symm _ _ close) cov
  exact fail ⟨T,H.f 1,tailReach reach turns.reach,endpt,(ringAt_zero r h) ▸ (H.adj 1 _).mpr (.inl rfl)⟩

/-- Every rotation-trapped order on a punctured prime dihedrant has a
minimum-matching preparation with disjoint terminal switches. Each tip
has two choices, and all four pairs are realized in at most two turns. -/
theorem minimum_endpoint_rectangle [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : EdgeChain (adj r) P) (support : ∀v,v∈P ↔ v≠h)
    (fail : ¬RotationExposure (adj r) P h) :
    ∃ Q, ∃ L R : EndSwitch (frame r),
      Reach (adj r) P Q ∧ (∀U,Reach (adj r) Q U → matchCount (mate r) Q≤matchCount (mate r) U) ∧
      Q=L.cap++L.pivot::L.rest ∧ Q.reverse=R.cap++R.pivot::R.rest ∧
      L.pivot.1≠R.pivot.1 ∧ L.pivot.1≠h.1 ∧ R.pivot.1≠h.1 ∧ L.other≠L.tip ∧ R.other≠R.tip ∧
      (∃J,L.rest=J++R.pivot::R.cap.reverse) ∧
      (∀ l b : Bool,∃n≤2,∃V, Rotations (adj r) n Q V ∧
        V.head?=some (if l then L.other else L.tip) ∧ V.getLast?=some (if b then R.other else R.tip)) ∧
      ∀ l b : Bool,let x := if l then L.other else L.tip
                   let z := if b then R.other else R.tip
                   adj r x h=false ∧ adj r z h=false ∧ adj r x z=false := by
  obtain ⟨Q,run,hm⟩:=least_order r P
  have pm:=reach_perm run
  have nq:=pm.nodup_iff.mpr nd
  have lq:=reach_path (frame r).symm leg run
  have sq (v) : v∈Q ↔ v≠h := pm.mem_iff.trans (support v)
  have fq : ¬RotationExposure (adj r) Q h := fun found=>fail (found.prepend run)
  have size:=path_long r h sq
  have ends : ∃ x z, Q.head?=some x ∧ Q.getLast?=some z := by
    cases Q with
    | nil => simp at size
    | cons a t =>
      obtain ⟨b,hb⟩:=Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil a t))
      exact ⟨a,b,rfl,hb⟩
  obtain ⟨x,z,head,last⟩:=ends
  obtain ⟨R,right,_,rp,rn⟩:=endpoint_switch r ord h nq lq sq fq hm head last
  have revleg : EdgeChain (adj r) Q.reverse := List.chain'_reverse.mpr (lq.imp (fun a b hb=>(frame r).symm a b hb))
  obtain ⟨L,left,_,lp,ln⟩:=endpoint_switch r ord h (List.nodup_reverse.mpr nq) revleg
    (fun v=>by simpa using sq v) (reverseFailure fq) (flipLeast hm) (by simpa using last) (by simpa using head)
  have ls : Q=L.cap++L.pivot::L.rest := by simpa using left
  have apart := minimum_ends_apart r ord h nq lq sq fq hm head last
  have separate : L.pivot.1≠R.pivot.1 := fun eqv=>apart (lp.symm.trans (eqv.trans rp))
  have ne : L.pivot≠R.pivot := fun ee=>separate (congrArg Prod.fst ee)
  have avoidR := minimum_avoids_puncture r h nq lq sq fq hm last
  have avoidL := minimum_avoids_puncture r h (List.nodup_reverse.mpr nq) revleg
    (fun v=>by simpa using sq v) (reverseFailure fq) (flipLeast hm) (by simpa using head : Q.reverse.getLast?=some x)
  have choices := minimum_two_tip_choices nq L R ls right ne hm
  refine ⟨Q,L,R,run,hm,ls,right,separate,lp ▸ avoidL,rp ▸ avoidR,ln,rn,
    minimum_switch_intervals nq L R ls right ne hm,choices,?_⟩
  intro l b
  obtain ⟨_,_,V,turns,leftEnd,rightEnd⟩:=choices l b
  exact endpoint_pair_obstructions r h lq sq fq _ _ ⟨V,turns.reach,leftEnd,rightEnd⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.endpoint_pair_obstructions
#print axioms CubicTrap.HaarPentagon.minimum_endpoint_rectangle
