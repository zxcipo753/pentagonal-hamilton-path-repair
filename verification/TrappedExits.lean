import FourGateTargets
import FirstDeparture
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes
open private CubicTrap.PentagonFactor.SaturatedRouting.ring_iff from FourGateTargets
open private CubicTrap.PentEscape.listing from PentEscapeFrame
variable {α ι : Type} {e : α → α → Bool}

private theorem demands : ∀k a b c z : Port, let s : Order := ⟨k,a,b,c,z⟩
    s.valid=true → ∀i : Port,
    (exitMask k (a,b) (c,z) i=true ↔ s.listed i=true ∨
      (pairedNeighbours k (a,b) (c,z)=true ∧ (i=b ∨ i=z))) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 8000000 in
  decide

/-- In a trapped arm neither port reached by rotations alone can give a
contact with any vertex outside the arm. -/
private theorem forbidden_exit (g : Frame α ι e) (C : Rim e g.mate)
    (s : Order) (A X Y : List α) (ha : A.getLast?=some (C.f s.k)) (v : s.valid=true)
    (leg : EdgeChain e (s.path C A X Y)) (trapped : ¬ CanGrowRight e (s.path C A X Y))
    (i : Port) (listed : s.listed i=true) (w : α) (outside : w∉s.path C A X Y) :
    e (g.mate (C.f i)) w=false := by
  obtain ⟨_,_,one,two⟩ := two_scheduled_exits g C s A X Y ha leg v
  have no (j : Port) (n : ℕ)
      (out : ∃ l≤n, ∃ q, QuietSteps g l (s.path C A X Y) q ∧ PortExit g q (C.f j))
      (edge : e (g.mate (C.f j)) w=true) : False := by
    obtain ⟨_,_,q,stay,t,step,tip,_⟩ := out
    exact trapped ⟨t,g.mate (C.f j),w,stay.quiet.root.tail step,tip,outside,edge⟩
  apply Bool.eq_false_iff.mpr
  intro edge
  simp only [Order.listed,Bool.or_eq_true,beq_iff_eq] at listed
  rcases listed with rfl|rfl
  · exact no _ _ one edge
  · exact no _ _ two edge

/-- For a saturated trapped arm, a local rejoining can expose a mate
adjacent to an outside vertex only in the neighbour-neighbour pairing.
In that pairing the only possible useful ports are the terminal ports
of the original two exterior excursions. Conversely both ports are
available to the single exchange if the indicated adjacency holds. -/
theorem trapped_exit_iff (g : Frame α ι e) (C : Rim e g.mate) (s : Order) (A X Y : List α)
    (ha : A.getLast?=some (C.f s.k)) (v : s.valid=true) (leg : EdgeChain e (s.path C A X Y))
    (trapped : ¬CanGrowRight e (s.path C A X Y)) (w : α) (outside : w∉s.path C A X Y)
    (i : Port) :
    (exitMask s.k (s.a,s.b) (s.c,s.z) i=true ∧ e (g.mate (C.f i)) w=true) ↔
    pairedNeighbours s.k (s.a,s.b) (s.c,s.z)=true ∧ (i=s.b ∨ i=s.z) ∧ e (g.mate (C.f i)) w=true := by
  have tab := demands s.k s.a s.b s.c s.z v i
  constructor
  · rintro ⟨eligible,ed⟩
    rcases tab.mp eligible with l|⟨pair,port⟩
    · rw [forbidden_exit g C s A X Y ha v leg trapped i l w outside] at ed
      contradiction
    · exact ⟨pair,port,ed⟩
  · rintro ⟨pair,port,ed⟩
    exact ⟨tab.mpr (.inr ⟨pair,port⟩),ed⟩

/-- A stopped arm determines a single actual pairing that simultaneously
tests every possible outside neighbour, independently of arm length. -/
theorem trapped_saturated_targets (g : Frame α ι e) (C : Rim e g.mate) {S : List α}
    (nd : S.Nodup) (leg : EdgeChain e S) (last : S.getLast?=some (C.f 0))
    (all : ∀i,Uses S (C.f i) (g.mate (C.f i))) (trapped : ¬CanGrowRight e S) :
    ∃k a b c : Port, HasPairing g C S k a b c 0 ∧ [k,a,b,c,0].Nodup ∧
      ∀w∉S, ∀i : Port,
        (exitMask k (a,b) (c,0) i=true ∧ e (g.mate (C.f i)) w=true) ↔
        pairedNeighbours k (a,b) (c,0)=true ∧ (i=b ∨ i=0) ∧ e (g.mate (C.f i)) w=true := by
  obtain ⟨k,a,b,c,A,X,Y,d,ka,bc,head,shape⟩ := saturated_strands_of_last g C nd leg last all
  let s : Order := ⟨k,a,b,c,0⟩
  have val : s.valid=true := by
    simp only [Order.valid,s,near,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨d,ka.symm⟩,bc.symm⟩
  change S=s.path C A X Y at shape
  subst S
  exact ⟨k,a,b,c,⟨A,X,Y,head,rfl⟩,d,fun w off i =>
    trapped_exit_iff g C s A X Y head val leg trapped w off i⟩
end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.trapped_saturated_targets
