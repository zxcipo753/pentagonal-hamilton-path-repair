import ApproachExtract
import ApproachGeometry
import FirstDeparture

namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.PortApproach.signatures
  CubicTrap.PentagonFactor.PortApproach.member from ApproachTable
open private CubicTrap.PentagonFactor.PortApproach.direct_step from ApproachGeometry
open private CubicTrap.PentagonFactor.MeetingRoutes.turn_phys from MeetingRoutes
open private CubicTrap.PentagonFactor.SaturatedRouting.lift_move from SaturatedGates
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {α ι : Type} {e : α → α → Bool}

/-- The five ports appear in cyclic order, and the only possible break is
between the third and fourth visits. -/
def terminalRimOrder (s : Layout Bool) : Bool :=
  !s.u && !s.v && !s.x &&
  ((s.b == s.a+1 && s.c == s.b+1 && s.d == s.c+1 && s.z == s.d+1) ||
   (s.b == s.a-1 && s.c == s.b-1 && s.d == s.c-1 && s.z == s.d-1))

private def immediateLoss (s : Layout Bool) := (List.finRange 5).any (direct s)
private def lossInTwo (s : Layout Bool) := immediateLoss s || neutral s immediateLoss

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem loss_table : CubicTrap.PentagonFactor.PortApproach.signatures.all (fun s => lossInTwo s == !terminalRimOrder s) = true := by
  decide +kernel

private theorem rimLive (B : Rim e m) (a b : Port) (ne : near a b=true) :
    e (B.f a) (B.f b)=true := by
  rcases of_decide_eq_true ne with l|r
  · exact (B.adj ..).mpr (.inr (.inl (congrArg B.f l)))
  · exact (B.adj ..).mpr (.inl (congrArg B.f r))

private theorem suffixTip (g : Frame α ι e) (B : Rim e g.mate) (A : List α)
    (s : Layout (Gaps α)) : (A++expr B.f g.mate s).getLast?=some (B.f s.z) := by
  exact (List.getLast?_append_of_ne_nil _ (by intro h; have t:=expr_last B.f g.mate s; rw [h] at t; cases t)).trans (expr_last ..)

private theorem direct_loss (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    (A : List α) (s : Layout (Gaps α)) (leg : EdgeChain e (A++expr B.f g.mate s))
    (hit : immediateLoss (mask s)=true) :
    ∃Q, Q∈rightMoves e (A++expr B.f g.mate s) ∧
    matchCount g.mate Q+1=matchCount g.mate (A++expr B.f g.mate s) := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp hit
  obtain ⟨Q,mv,last⟩ := CubicTrap.PentagonFactor.PortApproach.direct_step (m:=g.mate) (rimLive B) s t ok
  let path := A++expr B.f g.mate s
  have before := suffixTip g B A s
  have after : (A++Q).getLast?=some (g.mate (B.f t)) :=
    (List.getLast?_append_of_ne_nil _ (by rintro rfl; cases last)).trans last
  have step := CubicTrap.PentagonFactor.SaturatedRouting.lift_move A mv
  have one : g.block (B.f s.z)=g.block (B.f t) :=
    (CubicTrap.PentagonFactor.rim_blocks g B _).trans (CubicTrap.PentagonFactor.rim_blocks g B _).symm
  rcases right_trichotomy g leg step before after with same|gain|drop
  · exact (g.outside _ (same.1.symm.trans one)).elim
  · have eqv := B.f.injective (simple _ _ one gain.1.symm)
    obtain ⟨i,_,h⟩:=List.any_eq_true.mp ok
    have near' : near s.z t=true := by
      simp only [Bool.and_eq_true] at h
      exact h.2
    have diff : ∀i : Port,near i i=false := by decide
    rw [eqv,diff] at near'
    contradiction
  · have ct:=congrArg Multiset.card drop.2
    simp only [matching_card,Multiset.card_add,Multiset.card_singleton] at ct
    exact ⟨_,step,ct.symm⟩

/-- A full terminal pentagon entered from outside either has the cyclic word
with at most one middle excursion, or at most two right rotations remove
one matching edge in net. The first rotation, when needed, is neutral. -/
theorem terminal_matching_descent (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    {P : List α} {i : Port} (nd : P.Nodup) (leg : EdgeChain e P) (cover : ∀j,B.f j∈P)
    (front : ∀j,P.head?≠some (B.f j)) (back : P.getLast?=some (B.f i)) :
    (∃ A s, P=A++expr B.f g.mate s ∧ A.getLast?=some (g.mate (B.f s.a)) ∧
      (∀j,B.f j∉A) ∧ terminalRimOrder (mask s)=true) ∨
    (∃ n≤2, ∃Q, RightRun e g.mate 0 n P Q ∧ matchCount g.mate Q+1=matchCount g.mate P) := by
  obtain ⟨A,s,rfl,ad,anc,head,off⟩ := read_approach g B nd leg cover front back
  cases hn : terminalRimOrder (mask s) with
  | true => exact .inl ⟨A,s,rfl,head,off,hn⟩
  | false =>
    right
    have test := beq_iff_eq.mp (List.all_eq_true.mp loss_table (mask s) (CubicTrap.PentagonFactor.PortApproach.member _ ad anc))
    rw [hn] at test
    simp only [lossInTwo,Bool.not_false,Bool.or_eq_true] at test
    rcases test with now|prep
    · obtain ⟨Q,mv,loss⟩:=direct_loss g simple B A s leg now
      exact ⟨1,by decide,Q,.step (.start (Nat.zero_le _)) mv (Nat.zero_le _),loss⟩
    obtain ⟨j,_,ok⟩ := List.any_eq_true.mp prep
    simp only [Bool.and_eq_true] at ok
    have h:=ok
    let s' := s.turn rv j
    have mv := CubicTrap.PentagonFactor.SaturatedRouting.lift_move A
      (CubicTrap.PentagonFactor.MeetingRoutes.turn_phys (m:=g.mate) (rimLive B) s j h.1)
    have leg' := reach_path g.symm leg (Reach.right Reach.start mv)
    have hit : immediateLoss (mask s')=true := by simpa [s'] using h.2
    have one : g.block (B.f s.z)=g.block (B.f s'.z) :=
      (CubicTrap.PentagonFactor.rim_blocks g B _).trans (CubicTrap.PentagonFactor.rim_blocks g B _).symm
    have sig : matchingEdges g.mate (A++expr B.f g.mate s) = matchingEdges g.mate (A++expr B.f g.mate s') := by
      rcases right_trichotomy g leg mv (suffixTip g B A s) (suffixTip g B A s') with same|gain|drop
      · exact same.2
      · exact (g.outside _ (gain.1.symm.trans one.symm)).elim
      · exact (g.outside _ (drop.1.symm.trans one)).elim
    have cnt := congrArg Multiset.card sig
    simp only [matching_card] at cnt
    obtain ⟨Q,last,loss⟩ := direct_loss g simple B A s' leg' hit
    exact ⟨2,by decide,Q,.step (.step (.start (Nat.zero_le _)) mv (Nat.zero_le _)) last (Nat.zero_le _),loss.trans cnt.symm⟩

open private CubicTrap.PentagonFactor.PortApproach.suffix_model from ApproachExtract

private def sameTest (s : Layout Bool) : Bool :=
  !decide (Input s) || near s.a s.z || immediateLoss s || immediateLoss (s.flip id)

private def allBits := [false,true]
private def allEndWords : List (Layout Bool) := do
  let a ← List.finRange 5
  let r := (List.finRange 5).erase a
  let b ← r
  let r := r.erase b
  let c ← r
  let r := r.erase c
  let d ← r
  let z ← r.erase d
  let u ← allBits
  let v ← allBits
  let w ← allBits
  let x ← allBits
  let s : Layout Bool := ⟨a,b,c,d,z,u,v,w,x⟩
  guard (Input s)
  return s

private theorem all_end_member (s : Layout Bool) (ad : Input s) : s∈allEndWords := by
  rcases s with ⟨a,b,c,d,z,u,v,w,x⟩
  have uniq := ad.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at uniq
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange a,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,(List.mem_erase_of_ne (by tauto)).mpr (List.mem_finRange b),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange c
  apply List.mem_flatMap.mpr
  refine ⟨d,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange d
  apply List.mem_flatMap.mpr
  refine ⟨z,?_,?_⟩
  · repeat rw [List.mem_erase_of_ne (by tauto)]
    exact List.mem_finRange z
  have bit (b : Bool) : b∈allBits := by cases b <;> simp [allBits]
  apply List.mem_flatMap.mpr
  refine ⟨u,bit u,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨v,bit v,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w,bit w,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨x,bit x,?_⟩
  simp [guard,ad]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem same_table : allEndWords.all sameTest=true := by decide +kernel

/-- When the two ends lie in the same full pentagon, either its rim joins
them, or a single rotation at one of the ends discards a matching edge. -/
theorem one_turn_or_close (g : Frame α ι e) (simple : g.simplePorts) (B : Rim e g.mate)
    {P : List α} {i j : Port} (nd : P.Nodup) (leg : EdgeChain e P)
    (cover : ∀k,B.f k∈P) (head : P.head?=some (B.f i)) (last : P.getLast?=some (B.f j)) :
    e (B.f i) (B.f j)=true ∨
      ∃Q, Rotations e 1 P Q ∧ matchCount g.mate Q+1=matchCount g.mate P := by
  obtain ⟨s,rfl,ad⟩ := CubicTrap.PentagonFactor.PortApproach.suffix_model g B nd leg cover head last
  have hi := B.f.injective (Option.some.inj ((expr_head B.f g.mate s).symm.trans head))
  have hj := B.f.injective (Option.some.inj ((expr_last B.f g.mate s).symm.trans last))
  let w := mask s
  have valid := List.all_eq_true.mp same_table w (all_end_member _ ad)
  change sameTest (mask s)=true at valid
  simp only [sameTest,ad,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true] at valid
  rcases valid with (close|right)|left
  · exact .inl (hi ▸ hj ▸ rimLive B _ _ close)
  · obtain ⟨Q,mv,loss⟩ := direct_loss g simple B [] s (by simpa using leg) right
    exact .inr ⟨Q,.right .start (by simpa using mv),by simpa using loss⟩
  · have rev : EdgeChain e (expr B.f g.mate (s.flip rv)) := by
      simpa using List.chain'_reverse.mpr (leg.imp (fun a b h=>g.symm a b h))
    obtain ⟨Q,mv,loss⟩ := direct_loss g simple B [] (s.flip rv) (by simpa using rev) (by simpa using left)
    have turn : Rotations e 1 (expr B.f g.mate s).reverse Q :=
      .right .start (by simpa using mv)
    exact .inr ⟨Q.reverse,by simpa using SwitchGeometry.reverse_run turn,by
      simpa [←matching_card,matching_reverse] using loss⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.terminal_matching_descent
#print axioms CubicTrap.PentagonFactor.PortApproach.one_turn_or_close
