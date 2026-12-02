import TrappedExits
import ProtectedTargetHits
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape StrandRoutes
open private CubicTrap.PentagonFactor.SaturatedRouting.exit_drop from SaturatedAccess
open private CubicTrap.PentagonFactor.SaturatedRouting.nearby from ProtectedTargetHits
variable {α ι : Type} {e : α → α → Bool}

/-- A single strand decomposition supplies both the necessary test for each
outside target and the genuine shielded completion for each successful test. -/
theorem trapped_gate_repairs (g : Frame α ι e) (B C : Rim e g.mate) (K S : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (legal : EdgeChain e ((K++farArc B)++S))
    (shield : ¬Uses ((K++farArc B)++S) (B.f 4) (g.mate (B.f 4))) (abs : h∉S)
    (last : S.getLast?=some (C.f 0)) (all : ∀i,Uses S (C.f i) (g.mate (C.f i)))
    (trapped : ¬CanGrowRight e S) :
    ∃k a b c : Port, HasPairing g C S k a b c 0 ∧ [k,a,b,c,0].Nodup ∧
      (∀w∉S, ∀i : Port,
        (exitMask k (a,b) (c,0) i=true ∧ e (g.mate (C.f i)) w=true) ↔
        pairedNeighbours k (a,b) (c,0)=true ∧ (i=b ∨ i=0) ∧ e (g.mate (C.f i)) w=true) ∧
      (∀i : Port, pairedNeighbours k (a,b) (c,0)=true → (i=b ∨ i=0) →
        (RingNear g h (g.mate (C.f i)) → ProtectedFinish g B ((K++farArc B)++S) h 1) ∧
        (RingNear g (g.mate (B.f 3)) (g.mate (C.f i)) → ProtectedFinish g B ((K++farArc B)++S) h 3)) := by
  have leg := (List.chain'_append.mp legal).2.1
  obtain ⟨k,a,b,c,A,X,Y,div,ka,bc,head,shape⟩ := saturated_strands_of_last g C
    (List.nodup_append.mp nd).2.1 leg last all
  let s : Order := ⟨k,a,b,c,0⟩
  have val : s.valid=true := by
    simp only [Order.valid,s,near,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨div,ka.symm⟩,bc.symm⟩
  change S=s.path C A X Y at shape
  subst S
  have iffAt := trapped_exit_iff g C s A X Y head val leg trapped
  refine ⟨k,a,b,c,⟨A,X,Y,head,rfl⟩,div,iffAt,?_⟩
  intro i pair port
  have acc (ok : exitMask k (a,b) (c,0) i=true) : MateAccess g (s.path C A X Y) (C.f i) := by
    let I : Strand α := ⟨(a,b),X⟩
    let J : Strand α := ⟨(c,0),Y⟩
    obtain ⟨Q,pm,hq,cost,lq,matchQ,out⟩ := (realize_at_root g C A I J (t:=i) head leg).2
      ((port_table _ _ _ _ _ div i).2.trans ok)
    obtain ⟨T,mv,hl,drop⟩ := CubicTrap.PentagonFactor.SaturatedRouting.exit_drop g lq out
    exact ⟨Q,T,pm,hq,cost,lq,matchQ,mv,hl,drop⟩
  have protect := fun ok => guarded_mate_contacts g B K (s.path C A X Y) hole kl sh nd legal shield (acc ok)
  have dk := (List.nodup_append.mp nd).2.2 (List.mem_append_left _ (List.mem_of_getLast? kl))
  constructor
  · intro contact
    have ok := ((iffAt h abs i).mpr ⟨pair,port,CubicTrap.PentagonFactor.SaturatedRouting.nearby g contact⟩).1
    exact (protect ok).1 contact
  · intro contact
    have ok := ((iffAt _ dk i).mpr ⟨pair,port,CubicTrap.PentagonFactor.SaturatedRouting.nearby g contact⟩).1
    exact (protect ok).2 contact

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.trapped_gate_repairs
