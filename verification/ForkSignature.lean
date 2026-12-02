import MinimumPortForks

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.PortApproach.turned CubicTrap.PentagonFactor.PortApproach.right_form from TerminalSwitches
open private CubicTrap.RootMoves.split_unique from PentRootMoves
open private CubicTrap.HaarPentagon.physical_switch CubicTrap.HaarPentagon.sides from MinimumPortForks
variable {p : ℕ}

private theorem step_neutral {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}
    {P Q : List α} (one : Rotations e 1 P Q) (same : matchCount g.mate Q=matchCount g.mate P) :
    Neutral g P Q := by
  cases one with
  | right zero mv => cases zero; exact .right .start mv same.symm
  | left zero mv => cases zero; exact .left .start mv same.symm

private theorem neutral_trans {α ι : Type} {e : α → α → Bool} {g : Frame α ι e}
    {P Q T : List α} (first : Neutral g P Q) (last : Neutral g Q T) : Neutral g P T := by
  induction last with
  | start => exact first
  | right _ mv same ih => exact .right ih mv same
  | left _ mv same ih => exact .left ih mv same

/-- Disjoint terminal switches realize all four endpoint choices by quiet
turns, preserving the entire matching signature throughout. -/
theorem switch_fork_corners (r : ZMod p) {P : List (Vertex p)}
    (nd : P.Nodup) (L R : EndSwitch (frame r))
    (order : P=L.cap++L.pivot::L.rest) (ordR : P.reverse=R.cap++R.pivot::R.rest)
    (disjoint : ∃ J, L.rest=J++R.pivot::R.cap.reverse) (l b : Bool) :
    ∃ V, Neutral (frame r) P V ∧ V.head?=some (forkTip L l) ∧ V.getLast?=some (forkTip R b) := by
  obtain ⟨J,j⟩:=disjoint
  let X := if l then L.cap.reverse else L.cap
  let Q := X++L.pivot::L.rest
  have run : Neutral (frame r) P Q := by
    cases l
    · simpa [Q,X,←order] using (Neutral.start : Neutral (frame r) P P)
    · exact step_neutral (CubicTrap.PentagonFactor.PortApproach.turned L order).1
        (CubicTrap.PentagonFactor.PortApproach.turned L order).2
  have first : X.head?=some (forkTip L l) := by cases l <;> simp [X,forkTip,L.first,L.alternate]
  have headQ : Q.head?=some (forkTip L l) := by simp [Q,List.head?_append,first]
  have form : P=(L.cap++L.pivot::J)++R.pivot::R.cap.reverse := by rw [order,j]; simp
  have ps:=(CubicTrap.RootMoves.split_unique (form ▸ nd) (form.symm.trans (CubicTrap.PentagonFactor.PortApproach.right_form R ordR))).1
  have mark : (L.cap++L.pivot::J).getLast?=some (mate r R.pivot) := by rw [ps]; simpa using R.enters
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at mark
  have ent : (X++L.pivot::J).reverse.head?=some (mate r R.pivot) := by
    rw [List.head?_reverse,List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact mark
  let RR : EndSwitch (frame r) := {R with rest := (X++L.pivot::J).reverse, enters := ent}
  have rR : Q.reverse=RR.cap++RR.pivot::RR.rest := by
    simp [Q,j,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
  cases b
  · have endQ := congrArg List.head? rR
    exact ⟨Q,run,headQ,by simpa [RR,List.head?_append,R.first,forkTip] using endQ⟩
  · let U := RR.cap.reverse++RR.pivot::RR.rest
    have last : U.head?=some R.other := by simp [U,RR,List.head?_append,R.alternate]
    have uHead : U.reverse.head?=some (forkTip L l) := by
      have uf : U.reverse=(X++L.pivot::J)++R.pivot::R.cap := by
        simp [U,RR,List.reverse_append,List.reverse_cons,List.append_assoc]
      simp [uf,List.head?_append,first]
    have turn:=CubicTrap.PentagonFactor.PortApproach.turned RR rR
    have one : Rotations (adj r) 1 Q U.reverse := by simpa [U] using SwitchGeometry.reverse_run turn.1
    have same : matchCount (mate r) U.reverse=matchCount (mate r) Q := by
      simpa only [matchCount_reverse] using (show matchCount (mate r) U=matchCount (mate r) Q.reverse from turn.2)
    exact ⟨U.reverse,neutral_trans run (step_neutral one same),uHead,by simpa [forkTip] using last⟩

private theorem used_marked (r : ZMod p) (P : List (Vertex p)) (x : Vertex p) :
    Uses P x (mate r x) ↔ s(x,mate r x) ∈ matchingEdges (mate r) P := by
  classical
  have yes : marked (mate r) s(x,mate r x) := (marked_pair (mate r) (frame r).invol ..).mpr rfl
  simp [Uses,matchingEdges,yes]

theorem fork_of_signature (r : ZMod p) {P Q : List (Vertex p)} {a x y : Vertex p}
    (m : matchingEdges (mate r) P=matchingEdges (mate r) Q)
    (f : PortFork r P a x y) : PortFork r Q a x y := by
  simpa only [PortFork,used_marked,m] using f

/-- Ordered physical path fibre over a matching signature, with both
orientations retained and fixed punctured support. -/
def SignatureOrder (r : ZMod p) (h : Vertex p) (P T : List (Vertex p)) :=
  T.Nodup ∧ EdgeChain (adj r) T ∧ (∀v,v∈T ↔ v≠h) ∧ matchingEdges (mate r) T=matchingEdges (mate r) P

/-- Under the paired-fork hypotheses, a fixed matching supports exactly four
undirected Hamilton paths on the punctured graph. Oriented representatives
are indexed by two independent bits; each is reached by quiet end turns. -/
theorem four_signature_orders (r : ZMod p) (h : Vertex p) {Q : List (Vertex p)}
    (nd : Q.Nodup) (leg : EdgeChain (adj r) Q) (sq : ∀v,v∈Q ↔ v≠h)
    (L R : EndSwitch (frame r)) (ls : Q=L.cap++L.pivot::L.rest)
    (rs : Q.reverse=R.cap++R.pivot::R.rest) (disjoint : ∃ J,L.rest=J++R.pivot::R.cap.reverse)
    (apart : L.pivot.1≠R.pivot.1) (ln : L.other≠L.tip) (rn : R.other≠R.tip)
    (lf : PortFork r Q L.pivot L.tip L.other) (rf : PortFork r Q R.pivot R.tip R.other) :
    ∃ C : Bool → Bool → List (Vertex p),
      (∀ l b, Neutral (frame r) Q (C l b) ∧ (C l b).head?=some (forkTip L l) ∧
        (C l b).getLast?=some (forkTip R b)) ∧
      ∀ T, SignatureOrder r h Q T ↔ ∃ l b, T=C l b ∨ T=(C l b).reverse := by
  classical
  choose C corners using switch_fork_corners r nd L R ls rs disjoint
  refine ⟨C,corners,?_⟩
  have whole l b : SignatureOrder r h Q (C l b) := by
    have neutral:=(corners l b).1
    have pm:=reach_perm neutral.reach
    exact ⟨pm.nodup_iff.mpr nd,reach_path (frame r).symm leg neutral.reach,fun v=>pm.mem_iff.trans (sq v),
      (neutral.signature leg).1.symm⟩
  have rev {T} (ok : SignatureOrder r h Q T) : SignatureOrder r h Q T.reverse :=
    ⟨List.nodup_reverse.mpr ok.1,List.chain'_reverse.mpr (ok.2.1.imp (fun a b k=>(frame r).symm a b k)),
      fun v=>by simpa using ok.2.2.1 v, (matching_reverse ..).trans ok.2.2.2⟩
  have recover {T U : List (Vertex p)} (a : SignatureOrder r h Q T) (b : SignatureOrder r h Q U)
      (first : T.head?=U.head?) (last : T.getLast?=U.getLast?) : T=U := by
    apply path_rigidity (frame r) a.1 b.1 a.2.1 b.2.1 _ first last (a.2.2.2.trans b.2.2.2.symm)
    exact (List.perm_ext_iff_of_nodup a.1 b.1).mpr (fun v=>(a.2.2.1 v).trans (b.2.2.1 v).symm)
  have LL:=CubicTrap.HaarPentagon.physical_switch r L ls leg
  have RR:=CubicTrap.HaarPentagon.physical_switch r R rs (List.chain'_reverse.mpr (leg.imp (fun a b k=>(frame r).symm a b k)))
  have offL (l) : forkTip L l≠h := by
    have g:=whole l false
    exact (g.2.2.1 _).mp (List.mem_of_mem_head? (by simp [(corners l false).2.1]))
  have offR (b) : forkTip R b≠h := by
    have g:=whole false b
    exact (g.2.2.1 _).mp (List.mem_of_getLast? (corners false b).2.2)
  intro T
  constructor
  · intro valid
    have fL:=fork_of_signature r valid.2.2.2.symm lf
    have fR:=fork_of_signature r valid.2.2.2.symm rf
    have tendL:=port_fork_endpoint r valid.1 valid.2.1 (Ne.symm ln)
      ((valid.2.2.1 _).mpr (offL false)) ((valid.2.2.1 _).mpr (offL true)) (LL.1 false) (LL.1 true) L.oldRim L.newRim fL
    have tendR:=port_fork_endpoint r valid.1 valid.2.1 (Ne.symm rn)
      ((valid.2.2.1 _).mpr (offR false)) ((valid.2.2.1 _).mpr (offR true)) (RR.1 false) (RR.1 true) R.oldRim R.newRim fR
    have pair:=CubicTrap.HaarPentagon.sides (L:=L) (R:=R) (fun l b he=>apart ((LL.2 l).symm.trans
      ((congrArg Prod.fst he).trans (RR.2 b)))) tendL tendR
    obtain ⟨l,b,win|win⟩:=pair
    · exact ⟨l,b,.inl (recover valid (whole ..) (win.1.trans (corners l b).2.1.symm) (win.2.trans (corners l b).2.2.symm))⟩
    · exact ⟨l,b,.inr (recover valid (rev (whole ..)) (by simpa only [List.head?_reverse] using win.1.trans (corners l b).2.2.symm)
        (by simpa only [List.getLast?_reverse] using win.2.trans (corners l b).2.1.symm))⟩
  · rintro ⟨l,b,rfl|rfl⟩
    · exact whole ..
    · exact rev (whole ..)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_signature_orders
