import PortFork

namespace CubicTrap.HaarPentagon
open PentagonFactor PortApproach MeetingRoutes Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.HaarPentagon.terminal_fork from PortFork
open private CubicTrap.HaarPentagon.Least CubicTrap.HaarPentagon.least_order
  CubicTrap.HaarPentagon.flipLeast CubicTrap.HaarPentagon.reverseFailure
  CubicTrap.HaarPentagon.minimum_ends_apart CubicTrap.HaarPentagon.minimum_avoids_puncture from MinimumEndpointOrders
open private CubicTrap.Alternating.pair_mem from LadderLocal
variable {p : ℕ}

def forkTip {r : ZMod p} (S : EndSwitch (frame r)) (bit : Bool) := if bit then S.other else S.tip

/-- An ordered pair of endpoint choices, allowing either orientation of the physical path. -/
def ForkEnds {r : ZMod p} (L R : EndSwitch (frame r)) (T : List (Vertex p)) : Prop :=
  ∃ l b : Bool, (T.head?=some (forkTip L l) ∧ T.getLast?=some (forkTip R b)) ∨
    (T.head?=some (forkTip R b) ∧ T.getLast?=some (forkTip L l))

private theorem physical_switch (r : ZMod p) {Q : List (Vertex p)} (S : EndSwitch (frame r))
    (shape : Q=S.cap++S.pivot::S.rest) (leg : EdgeChain (adj r) Q) :
    (∀bit, adj r S.pivot (forkTip S bit)=true) ∧
    (∀bit, (forkTip S bit).1=S.pivot.1) := by
  obtain ⟨T,hT⟩ := List.getLast?_eq_some_iff.mp S.alternate
  have old : Uses Q S.other S.pivot := by
    rw [shape,hT,List.append_assoc]
    exact CubicTrap.Alternating.pair_mem T S.other S.pivot S.rest
  have bytes (b : Bool) : adj r S.pivot (forkTip S b)=true := by
    cases b
    · exact (frame r).symm _ _ S.chord
    · exact uses_legal (frame r).symm leg (uses_symm old)
  refine ⟨bytes,?_⟩
  intro b
  have ch := ((graph_adj r _ _).mp (bytes b))
  have no : mate r S.pivot≠forkTip S b := by cases b <;> first | exact S.oldRim | exact S.newRim
  exact ((ch.resolve_left (fun he=>no he.symm)).1).symm

private theorem sides {r : ZMod p} {L R : EndSwitch (frame r)} {T : List (Vertex p)}
    (different : ∀l b,forkTip L l ≠ forkTip R b)
    (left : IsEnd T L.tip ∨ IsEnd T L.other) (right : IsEnd T R.tip ∨ IsEnd T R.other) : ForkEnds L R T := by
  have get (S : EndSwitch (frame r)) (one : IsEnd T S.tip ∨ IsEnd T S.other) : ∃b,IsEnd T (forkTip S b) :=
    one.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
  obtain ⟨l,left⟩:=get L left
  obtain ⟨b,right⟩:=get R right
  refine ⟨l,b,?_⟩
  rcases left with hl|hl <;> rcases right with hr|hr
  · exact (different l b (Option.some.inj (hl.symm.trans hr))).elim
  · exact .inl ⟨hl,hr⟩
  · exact .inr ⟨hr,hl⟩
  · exact (different l b (Option.some.inj (hl.symm.trans hr))).elim

/-- A trapped rotation component admits a preparation with two distinct
terminal blocks. On every punctured Hamilton ordering, the two recorded
three-port matching patterns force the endpoints, up to orientation, into
the original rectangle. No reachability or fixed-block assumption is imposed
on that candidate ordering. -/
theorem minimum_port_forks [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : EdgeChain (adj r) P) (span : ∀v,v∈P ↔ v≠h)
    (fail : ¬RotationExposure (adj r) P h) :
    ∃ Q, ∃ L R : EndSwitch (frame r),
      Reach (adj r) P Q ∧ (∀U, Reach (adj r) Q U → matchCount (mate r) Q ≤ matchCount (mate r) U) ∧
      Q=L.cap++L.pivot::L.rest ∧ Q.reverse=R.cap++R.pivot::R.rest ∧
      L.pivot.1≠R.pivot.1 ∧ R.other≠R.tip ∧ L.other≠L.tip ∧
      PortFork r Q L.pivot L.tip L.other ∧ PortFork r Q R.pivot R.tip R.other ∧
      (∀l b : Bool, adj r (forkTip L l) h=false ∧ adj r (forkTip R b) h=false ∧
        adj r (forkTip L l) (forkTip R b)=false) ∧
      ∀ T : List (Vertex p), T.Nodup → EdgeChain (adj r) T → (∀v,v∈T ↔ v≠h) →
        PortFork r T L.pivot L.tip L.other → PortFork r T R.pivot R.tip R.other → ForkEnds L R T := by
  obtain ⟨Q,reach,hm⟩:=CubicTrap.HaarPentagon.least_order r P
  have pm:=reach_perm reach
  have nq:=pm.nodup_iff.mpr nd
  have lq:=reach_path (frame r).symm leg reach
  have sq (v) : v∈Q ↔ v≠h := pm.mem_iff.trans (span v)
  have fq : ¬RotationExposure (adj r) Q h := fun found=>fail (found.prepend reach)
  have size:=path_long r h sq
  have ends : ∃ x z, Q.head?=some x ∧ Q.getLast?=some z := by
    cases Q with
    | nil => simp at size
    | cons a t =>
      obtain ⟨b,hb⟩:=Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil a t))
      exact ⟨a,b,rfl,hb⟩
  obtain ⟨x,z,head,last⟩:=ends
  obtain ⟨R,right,_,rp,rn,rf⟩:=CubicTrap.HaarPentagon.terminal_fork r ord h nq lq sq fq hm head last
  have revleg : EdgeChain (adj r) Q.reverse := List.chain'_reverse.mpr (lq.imp (fun a b hb=>(frame r).symm a b hb))
  have revspan (v) : v∈Q.reverse ↔ v≠h := by simpa using sq v
  have revfail:=CubicTrap.HaarPentagon.reverseFailure fq
  have revmin:=CubicTrap.HaarPentagon.flipLeast hm
  obtain ⟨L,left,_,lp,ln,lf⟩:=CubicTrap.HaarPentagon.terminal_fork r ord h (List.nodup_reverse.mpr nq) revleg
    revspan revfail revmin (by simpa using last) (by simpa using head)
  have ls : Q=L.cap++L.pivot::L.rest := by simpa using left
  have apart:=CubicTrap.HaarPentagon.minimum_ends_apart r ord h nq lq sq fq hm head last
  have lhs:=CubicTrap.HaarPentagon.minimum_avoids_puncture r h (List.nodup_reverse.mpr nq) revleg revspan
    revfail revmin (by simpa using head : Q.reverse.getLast?=some x)
  have rhs:=CubicTrap.HaarPentagon.minimum_avoids_puncture r h nq lq sq fq hm last
  have sep : L.pivot.1≠R.pivot.1 := fun e=>apart (lp.symm.trans (e.trans rp))
  have LL:=physical_switch r L ls lq
  have RR:=physical_switch r R right revleg
  refine ⟨Q,L,R,reach,hm,ls,right,sep,rn,ln,(portFork_reverse ..).mp lf,rf,?_,?_⟩
  · intro l b
    obtain ⟨_,_,T,run,h1,h2⟩:= minimum_two_tip_choices nq L R ls right (fun e=>sep (congrArg Prod.fst e)) hm l b
    exact endpoint_pair_obstructions r h lq sq fq _ _ ⟨T,run.reach,h1,h2⟩
  · intro T nt lt st fL fR
    have insideL b : forkTip L b ∈ T := (st _).mpr (fun e=>lhs (lp.symm.trans ((LL.2 b).symm.trans (congrArg Prod.fst e))))
    have insideR b : forkTip R b ∈ T := (st _).mpr (fun e=>rhs (rp.symm.trans ((RR.2 b).symm.trans (congrArg Prod.fst e))))
    exact sides (fun l b e=>sep ((LL.2 l).symm.trans ((congrArg Prod.fst e).trans (RR.2 b))))
      (port_fork_endpoint r nt lt (Ne.symm ln) (insideL false) (insideL true) (LL.1 false) (LL.1 true) L.oldRim L.newRim fL)
      (port_fork_endpoint r nt lt (Ne.symm rn) (insideR false) (insideR true) (RR.1 false) (RR.1 true) R.oldRim R.newRim fR)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.minimum_port_forks
