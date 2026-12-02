import ApproachGeometry
import ApproachExtract
namespace CubicTrap.PentagonFactor.PortApproach
open MeetingRoutes Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open StrandRoutes (near)
open private CubicTrap.PentagonFactor.PortApproach.approachAux
  CubicTrap.PentagonFactor.PortApproach.prefixedRight from ApproachGeometry
open private CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
open private CubicTrap.HaarPentagon.last_guard from ProtectedDrop
variable {α ι : Type} {e : α → α → Bool}

/-- Data read before either endpoint moves. The target-side mate is on this arm;
the other ports of the target pentagon may be on either arm or in the middle. -/
structure ArmApproach [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate) (f : α) (L : List α) where
  source : Rim e g.mate
  stem : List α
  word : Layout (Gaps α)
  port : Port
  arrival : Port
  shape : L=stem++expr source.f g.mate word
  link : g.mate (source.f port)=C.f arrival
  own : C.f arrival∈L
  allowed : withoutEdge e f (g.mate f) (source.f port) (g.mate (source.f port))=true
  test : reachPort (depth (mask word)) (mask word) port=true

private theorem arm_run [DecidableEq α] (g : Frame α ι e) (C : Rim e g.mate) (f : α)
    {L : List α} (a : ArmApproach g C f L) (nd : L.Nodup) (leg : EdgeChain e L) :
    ∃d≤depth (mask a.word)+1, ∃U i, RightRun (withoutEdge e f (g.mate f)) g.mate 0 d L U ∧
      U.getLast?=some (C.f i) := by
  have rim (x y : Port) (nearby : near x y=true) : withoutEdge e f (g.mate f) (a.source.f x) (a.source.f y)=true := by
    apply CubicTrap.PentagonFactor.clear_rim g
    · rcases of_decide_eq_true nearby with hh|hh
      · exact (a.source.adj ..).mpr (.inr (.inl (congrArg a.source.f hh)))
      · exact (a.source.adj ..).mpr (.inl (congrArg a.source.f hh))
    · exact fun h => a.source.external x y h.symm
  obtain ⟨d,b,U,i,_,rr,tip⟩ := CubicTrap.PentagonFactor.PortApproach.approachAux g a.source C
    a.stem a.port a.arrival a.link rim a.allowed (fun _ _=>withoutEdge_le e f (g.mate f))
    _ a.word a.test (a.shape ▸ nd) (a.shape ▸ leg) (a.shape ▸ a.own)
  exact ⟨d,b,U,i,a.shape ▸ rr,tip⟩

/-- The two words are tested on the *initial* arms. Turning one end, switching,
and turning the other realizes the meeting without recomputing either test. -/
theorem two_arm_approach [DecidableEq α] (G : SimpleGraph α) (g : Frame α ι e)
    (C : Rim e g.mate) (L M R : List α) {h f : α} {exit : Port}
    (left : ArmApproach g C f L) (right : ArmApproach g C f R)
    (rep : ∀x y,e x y=true ↔ G.Adj x y) (nd : ((L.reverse++M)++R).Nodup)
    (leg : EdgeChain e ((L.reverse++M)++R)) (span : ∀v,v∈((L.reverse++M)++R) ↔ v≠h)
    (cover : ∀i,C.f i∈((L.reverse++M)++R)) (sees : e (g.mate (C.f exit)) h=true)
    (safe : ¬Uses ((L.reverse++M)++R) f (g.mate f)) :
    (∃a≤depth (mask left.word)+1, ∃b≤depth (mask right.word)+1,
      ∃U V i j, RightRun (withoutEdge e f (g.mate f)) g.mate 0 a L U ∧
      RightRun (withoutEdge e f (g.mate f)) g.mate 0 b R V ∧
      Rotations (withoutEdge e f (g.mate f)) (a+b) ((L.reverse++M)++R) ((U.reverse++M)++V) ∧
      ((U.reverse++M)++V).head?=some (C.f i) ∧ ((U.reverse++M)++V).getLast?=some (C.f j)) ∧
    HoleSubdivision.HoleGraph.ExchangeRepair G h 2 ((L.reverse++M)++R) := by
  have leftLeg : EdgeChain e L := (List.chain'_reverse.mp (List.chain'_append.mp
    (List.chain'_append.mp leg).1).1).imp (fun _ _ ed=>g.symm _ _ ed)
  obtain ⟨a,ca,U,i,ru,ui⟩ := arm_run g C f left (List.nodup_reverse.mp nd.of_append_left.of_append_left) leftLeg
  obtain ⟨b,cb,V,j,rv,vj⟩ := arm_run g C f right nd.of_append_right (List.chain'_append.mp leg).2.1
  have lrun : Rotations (withoutEdge e f (g.mate f)) a ((L.reverse++M)++R) ((U.reverse++M)++R) := by
    simpa [List.reverse_append,List.append_assoc] using SwitchGeometry.reverse_run
      (CubicTrap.PentagonFactor.PortApproach.prefixedRight (R.reverse++M.reverse) ru).rotations
  have both := lrun.trans (CubicTrap.PentagonFactor.PortApproach.prefixedRight (U.reverse++M) rv).rotations
  have front : ((U.reverse++M)++V).head?=some (C.f i) := by simp [List.head?_append,ui]
  have back : ((U.reverse++M)++V).getLast?=some (C.f j) :=
    (List.getLast?_append_of_ne_nil _ (by rintro rfl; cases vj)).trans vj
  have trace := shielded_trace safe both.reach
  have perm := reach_perm both.reach
  exact ⟨⟨a,ca,b,cb,U,V,i,j,ru,rv,both,front,back⟩,full_repair_after_meeting G g C rep nd leg span
    trace.reach (fun i=>perm.mem_iff.mpr (cover i)) front back sees (CubicTrap.HaarPentagon.last_guard safe trace)⟩

end CubicTrap.PentagonFactor.PortApproach
#print axioms CubicTrap.PentagonFactor.PortApproach.two_arm_approach
