import MinimumPortClosure

namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating PentEscape PentagonFactor PortApproach
open private CubicTrap.PentagonFactor.PortApproach.pivot_front from CrossedTerminalExchange
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.used_oriented from PentSaturation

variable {p : Nat}
private theorem close_exposes (r : ZMod p) (h : Vertex p) {P : List (Vertex p)}
    (law : EdgeChain (adj r) P) (span : ∀v,v∈P ↔ v≠h) {k} (win : ClosesWithin (adj r) k P) :
    RotationExposure (adj r) P h := by
  obtain ⟨_,_,Q,x,z,run,hx,hz,edge⟩ := win
  have seen := (reach_perm run.reach).mem_iff.mpr
    ((span (mate r h)).mpr (fun same => (frame r).outside h (congrArg (frame r).block same)))
  obtain ⟨U,_,_,more,tip⟩ := closed_expose_bounded (reach_path (frame r).symm law run.reach)
    hx hz ((frame r).symm _ _ edge) seen
  exact ⟨U,mate r h,tailReach run.reach more.reach,tip,(frame r).symm _ _ (((frame r).adj ..).mpr (.inl rfl))⟩

/-- In the adjacent-port case the two partners occur in the same order as
the tips whenever the rotation component fails to expose the hole. The
reverse consecutive order closes the punctured path in one turn. -/
theorem aligned_partner_order (r : ZMod p) (h : Vertex p) (B : Rim (adj r) (mate r))
    {P : List (Vertex p)} (nd : P.Nodup) (law : EdgeChain (adj r) P) (span : ∀v,v∈P ↔ v≠h)
    (hd : P.head?=some (mate r (B.f 1))) (tl : P.getLast?=some (mate r (B.f 2)))
    (unused : ¬Uses P (B.f 1) (mate r (B.f 1))) (fail : ¬RotationExposure (adj r) P h) :
    ∃ A C, P=A++B.f 1::B.f 2::C := by
  have live (j : Fin 5) : adj r (mate r (B.f j)) (B.f j)=true :=
    (frame r).symm _ _ ((B.adj j _).mpr (.inr (.inr rfl)))
  have inside : B.f 1∈P := (span _).mpr
    (fun eqv=>fail ⟨P,_,.start,.inl hd,eqv ▸ live 1⟩)
  have side := CubicTrap.PentagonFactor.forced_two (a:=B.f 0) (b:=B.f 2) nd inside
    (fun en=>en.elim (fun e=>B.external 1 1 (Option.some.inj (hd.symm.trans e)))
      (fun e=>B.external 2 1 (Option.some.inj (tl.symm.trans e))))
    (fun v used=>((B.adj 1 v).mp (uses_legal (frame r).symm law used)).elim Or.inl
      (fun out=>out.elim Or.inr (fun eqv=>(unused (eqv ▸ used)).elim)))
  rcases CubicTrap.PentagonFactor.used_oriented side.2 with ok|⟨A,C,shape⟩
  · exact ok
  · exfalso
    apply fail
    apply close_exposes r h law span (k:=1)
    let T := A++[B.f 2]
    have sh : P=T++B.f 1::C := by simpa [T] using shape
    have ne : C≠[] := by
      intro c0
      have ends : P.getLast?=some (B.f 1) := by rw [sh,c0]; simp
      exact B.external 2 1 (Option.some.inj (tl.symm.trans ends))
    have first : T.head?=some (mate r (B.f 1)) := by
      have nn : T≠[] := by simp [T]
      simpa only [sh,List.head?_append_of_ne_nil _ nn] using hd
    have lastT : T.getLast?=some (B.f 2) := by simp [T]
    have keep : C.getLast?=some (mate r (B.f 2)) := by
      rw [sh,show T++B.f 1::C=(T++[B.f 1])++C by simp,List.getLast?_append_of_ne_nil _ ne] at tl
      exact tl
    have rot:=CubicTrap.PentagonFactor.PortApproach.pivot_front T C (B.f 1) _ _ first lastT (live 1)
    refine ⟨1,by decide,_,B.f 2,mate r (B.f 2),sh ▸ rot,?_,?_,(frame r).symm _ _ (live 2)⟩
    · simp [List.head?_append,lastT]
    · rw [show T.reverse++B.f 1::C=(T.reverse++[B.f 1])++C by simp,List.getLast?_append_of_ne_nil _ ne]
      exact keep

/-- A tip can use a two-edge exchange as soon as its unused matching edge
ends at one of the two far ports relative to the hole's matching partner.
Only the final preparation has to avoid the edge. -/
theorem reached_far_mate_repairs (r : ZMod p) (h : Vertex p) {P U : List (Vertex p)}
    (nd : P.Nodup) (law : EdgeChain (adj r) P) (span : ∀v,v∈P ↔ v≠h)
    (run : Reach (adj r) P U) (H : Rim (adj r) (mate r)) (center : mate r (H.f 0)=h)
    (i : Fin 5) (far : i=2 ∨ i=3) (unused : ¬Uses U (H.f i) (mate r (H.f i)))
    (tip : IsEnd U (mate r (H.f i))) :
    HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P := by
  have pm := reach_perm run
  obtain ⟨V,uv,cost,legal,exposed⟩ := ShieldEndpoint.outer_tip_repairs (frame r) H center far
    (pm.nodup_iff.mpr nd) (reach_path (frame r).symm law run) (fun v=>pm.mem_iff.trans (span v)) unused tip
  apply TwoExchangeExposure.full (graph r) h (fun _ _=>Iff.rfl) nd span
  refine ⟨U,V,run,uv,cost,legal,V,H.f 0,.start,exposed,?_⟩
  exact center ▸ ((H.adj 0 _).mpr (.inr (.inr rfl)))

/-- A physical counterexample would admit a matching minimum whose four
joint tip choices obey both common-destination exclusions and whose tip
partners avoid the two far ports in the pentagon of the hole's mate. -/
theorem full_rectangle_restrictions [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (law : EdgeChain (adj r) P) (span : ∀v,v∈P ↔ v≠h)
    (fail : ¬HoleSubdivision.HoleGraph.ExchangeRepair (graph r) h 2 P) :
    ∃ Q, ∃ L R : EndSwitch (frame r), Reach (adj r) P Q ∧
      (∀V, Reach (adj r) Q V → matchCount (mate r) Q ≤ matchCount (mate r) V) ∧
      L.pivot.1≠R.pivot.1 ∧ L.other≠L.tip ∧ R.other≠R.tip ∧
      ∀ l b : Bool, let x:=if l then L.other else L.tip
                    let z:=if b then R.other else R.tip
                    ∃ U,Reach (adj r) Q U ∧ U.head?=some x ∧ U.getLast?=some z ∧
                      ¬Uses U x (mate r x) ∧ ¬Uses U z (mate r z) ∧
                      (∀B : Rim (adj r) (mate r), ¬(x=mate r (B.f 1) ∧ z=mate r (B.f 3))) ∧
                      (∀B : Rim (adj r) (mate r), x=mate r (B.f 1) → z=mate r (B.f 2) →
                        ∃ A C, U=A++B.f 1::B.f 2::C) ∧
                      ∀ (H : Rim (adj r) (mate r)), mate r (H.f 0)=h →
                        ∀i : Fin 5, i=2 ∨ i=3 → x≠mate r (H.f i) ∧ z≠mate r (H.f i) := by
  have trapped : ¬RotationExposure (adj r) P h := by
    intro reach
    apply fail
    apply TwoExchangeExposure.full (graph r) h (fun _ _=>Iff.rfl) nd span
    exact ⟨P,P,.start,.refl _,⟨edges P,0,0,by simp,by simp,by simp,by simp⟩,law,reach⟩
  obtain ⟨Q,L,R,pr,minimal,apart,nl,nr,all⟩:=minimum_rectangle_common_destinations r ord h nd law span trapped
  refine ⟨Q,L,R,pr,minimal,apart,nl,nr,?_⟩
  intro l b
  obtain ⟨U,qu,_,hd,tl,ux,uz,avoid⟩ := all l b
  have run:=tailReach pr qu
  have pm:=reach_perm run
  have stays : ¬RotationExposure (adj r) U h := fun w=>trapped (w.prepend run)
  have back {t : Vertex p} (no : ¬Uses U t (mate r t)) {y : Vertex p} (eqv : t=mate r y) :
      ¬Uses U y (mate r y) := by
    intro use
    apply no
    rw [eqv,show mate r (mate r y)=y from (frame r).invol y]
    exact uses_symm use
  refine ⟨U,qu,hd,tl,ux,uz,avoid,?_,?_⟩
  · intro B left right
    exact aligned_partner_order r h B (pm.nodup_iff.mpr nd) (reach_path (frame r).symm law run)
      (fun v=>pm.mem_iff.trans (span v)) (hd.trans (congrArg some left)) (tl.trans (congrArg some right))
      (back ux left) stays
  · intro H center i far
    exact ⟨fun eqv=>fail (reached_far_mate_repairs r h nd law span run H center i far
          (back ux eqv) (.inl (hd.trans (congrArg some eqv)))),
      fun eqv=>fail (reached_far_mate_repairs r h nd law span run H center i far
          (back uz eqv) (.inr (tl.trans (congrArg some eqv))))⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.full_rectangle_restrictions
#print axioms CubicTrap.HaarPentagon.aligned_partner_order
#print axioms CubicTrap.HaarPentagon.reached_far_mate_repairs
