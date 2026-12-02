import TerminalMatchingDescent
import FrontCount

namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.RootMoves.split_unique from PentRootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- A terminal portion with a quiet switch about a rim neighbour of the tip.
The part is read from the tip toward the other endpoint. -/
structure EndSwitch (g : Frame α ι e) where
  tip : α
  other : α
  pivot : α
  cap : List α
  rest : List α
  first : cap.head?=some tip
  alternate : cap.getLast?=some other
  enters : rest.head?=some (g.mate pivot)
  chord : e tip pivot=true
  oldRim : g.mate pivot≠tip
  newRim : g.mate pivot≠other

private theorem turned {g : Frame α ι e} {P : List α} (L : EndSwitch g) (order : P=L.cap++L.pivot::L.rest) :
    Rotations e 1 P (L.cap.reverse++L.pivot::L.rest) ∧
    matchCount g.mate (L.cap.reverse++L.pivot::L.rest)=matchCount g.mate P := by
  have tip : P.head?=some L.tip := by rw [order]; simp [List.head?_append,L.first]
  obtain ⟨S,hs⟩ := List.head?_eq_some_iff.mp (show L.cap.reverse.head?=some L.other by simpa using L.alternate)
  let Q := L.cap.reverse++L.pivot::L.rest
  have mv : Pivot e P.reverse L.tip L.pivot L.other Q.reverse := by
    refine ⟨by simpa using tip,L.chord,L.rest.reverse,S,?_,?_⟩
    · rw [order]; simp [List.reverse_append,List.reverse_cons,hs,List.append_assoc]
    · simp [Q,List.reverse_append,List.reverse_cons,List.append_assoc,←hs]
  have turn : Rotations e 1 P.reverse Q.reverse := .right .start mv.move
  have count := matchCount_neutral g.mate g.invol mv.balance L.oldRim L.newRim
  exact ⟨by simpa using SwitchGeometry.reverse_run turn,by simpa [←matching_card,matching_reverse] using count⟩

private theorem right_form {g : Frame α ι e} {P : List α} (R : EndSwitch g) (ordR : P.reverse=R.cap++R.pivot::R.rest) :
    P=R.rest.reverse++R.pivot::R.cap.reverse := by
  simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using congrArg List.reverse ordR

/-- At a minimum the two local switch intervals cannot interleave. If the
right pivot lay inside the left interval, the left switch would turn the
entering matching edge into a deletable successor of the right pivot. -/
theorem minimum_switch_intervals {g : Frame α ι e} {P : List α}
    (nd : P.Nodup) (L R : EndSwitch g)
    (order : P=L.cap++L.pivot::L.rest) (ordR : P.reverse=R.cap++R.pivot::R.rest)
    (distinct : L.pivot≠R.pivot)
    (minimal : ∀Q,Reach e P Q → matchCount g.mate P≤matchCount g.mate Q) :
    ∃J, L.rest=J++R.pivot::R.cap.reverse := by
  have rp:=right_form R ordR
  have full : R.pivot∈P := by rw [rp]; simp
  have absent : R.pivot∉L.cap := by
    intro inside
    obtain ⟨I,T,hs⟩:=List.append_of_mem inside
    have splitI : P=I++R.pivot::(T++L.pivot::L.rest) := by rw [order,hs]; simp
    obtain ⟨ip,_⟩:=CubicTrap.RootMoves.split_unique (splitI ▸ nd) (splitI.symm.trans rp)
    obtain ⟨M,hR⟩:=List.head?_eq_some_iff.mp R.enters
    have ip' : I.reverse=g.mate R.pivot::M := by simpa [ip] using hR
    let Q:=L.cap.reverse++L.pivot::L.rest
    have turn:=turned L order
    let start:=T.reverse
    let tail:=M++L.pivot::L.rest
    have shape : Q=start++R.pivot::g.mate R.pivot::tail := by
      simp [Q,start,tail,hs,List.reverse_cons,List.reverse_append,List.append_assoc,ip']
    have unchanged : Q.getLast?=P.getLast? := by
      rw [order]; dsimp [Q]; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    have tip : Q.getLast?=some R.tip := by
      rw [unchanged,rp]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have ne : R.cap.reverse≠[] := by intro hc; have h:=R.first; simp [show R.cap=[] by simpa using hc] at h
      simpa [List.getLast?_cons,ne] using (show (R.pivot::R.cap.reverse).getLast?=some R.tip by
        simp [List.getLast?_cons,R.first])
    let W:=start++R.pivot::(g.mate R.pivot::tail).reverse
    have cut : Pivot e Q R.tip R.pivot (g.mate R.pivot) W :=
      ⟨tip,R.chord,start,tail,shape,rfl⟩
    have low:=matchCount_gain g.mate g.invol cut.balance.symm rfl R.oldRim
    have bound:=minimal W ((turn.1.reach).right cut.move)
    have same : matchCount g.mate Q=matchCount g.mate P := turn.2
    omega
  have inRest : R.pivot∈L.rest := by
    rw [order] at full
    simpa [absent,Ne.symm distinct] using full
  obtain ⟨J,K,h⟩:=List.append_of_mem inRest
  have split : P=(L.cap++L.pivot::J)++R.pivot::K := by rw [order,h]; simp
  obtain ⟨_,hk⟩:=CubicTrap.RootMoves.split_unique (split ▸ nd) (split.symm.trans rp)
  exact ⟨J,h.trans (by rw [hk])⟩

/-- All four combinations of the two terminal switches are simultaneously
attainable at a minimum. The bound counts changes of either end. -/
theorem minimum_two_tip_choices {g : Frame α ι e} {P : List α}
    (nd : P.Nodup) (L R : EndSwitch g)
    (order : P=L.cap++L.pivot::L.rest) (ordR : P.reverse=R.cap++R.pivot::R.rest)
    (distinct : L.pivot≠R.pivot)
    (minimal : ∀Q,Reach e P Q → matchCount g.mate P≤matchCount g.mate Q)
    (l r : Bool) :
    ∃n≤2, ∃Q,Rotations e n P Q ∧
      Q.head?=some (if l then L.other else L.tip) ∧
      Q.getLast?=some (if r then R.other else R.tip) := by
  obtain ⟨J,j⟩:=minimum_switch_intervals nd L R order ordR distinct minimal
  let X := if l then L.cap.reverse else L.cap
  let Q := X++L.pivot::L.rest
  have run : Rotations e (if l then 1 else 0) P Q := by
    cases l
    · simpa [Q,X,←order] using (Rotations.start : Rotations e 0 P P)
    · exact (turned L order).1
  have first : X.head?=some (if l then L.other else L.tip) := by
    cases l <;> simp [X,L.first,L.alternate]
  have hQ : Q.head?=some (if l then L.other else L.tip) := by simp [Q,List.head?_append,first]
  have form : P=(L.cap++L.pivot::J)++R.pivot::R.cap.reverse := by rw [order,j]; simp
  have ps:=(CubicTrap.RootMoves.split_unique (form ▸ nd) (form.symm.trans (right_form R ordR))).1
  have mark : (L.cap++L.pivot::J).getLast?=some (g.mate R.pivot) := by rw [ps]; simpa using R.enters
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at mark
  have ent : (X++L.pivot::J).reverse.head?=some (g.mate R.pivot) := by
    rw [List.head?_reverse,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact mark
  let RR : EndSwitch g := {R with rest := (X++L.pivot::J).reverse, enters := ent}
  have rR : Q.reverse=RR.cap++RR.pivot::RR.rest := by
    simp [Q,j,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
  cases r
  · have endQ := congrArg List.head? rR
    refine ⟨_,by cases l <;> decide,Q,run,hQ,?_⟩
    simpa [RR,List.head?_append,R.first] using endQ
  · let U := RR.cap.reverse++RR.pivot::RR.rest
    have last : U.head?=some R.other := by simp [U,RR,List.head?_append,R.alternate]
    have uHead : U.reverse.head?=some (if l then L.other else L.tip) := by
      have uf : U.reverse=(X++L.pivot::J)++R.pivot::R.cap := by
        simp [U,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
      simp [uf,List.head?_append,first]
    have endRun : Rotations e 1 Q U.reverse := by simpa [U] using SwitchGeometry.reverse_run (turned RR rR).1
    exact ⟨_,by cases l <;> decide,U.reverse,run.trans endRun,uHead,by simpa using last⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.minimum_switch_intervals
#print axioms CubicTrap.PentagonFactor.PortApproach.minimum_two_tip_choices
