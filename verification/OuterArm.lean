import ArcExits
import ArmDescent
import PuncturedFull

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.rim_surject CubicTrap.PentagonFactor.head_mem from PuncturedDensity
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.dense_size_plus from PuncturedFull
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e k : α→α→Bool}

theorem UpToReverse.forget {P Q : List α} (run : UpToReverse k P Q)
    (le : ∀ x y,k x y=true → e x y=true) : UpToReverse e P Q := by
  have lift {X Y : List α} (r : Reach k X Y) : Reach e X Y := by
    induction r with
    | start => exact .start
    | right _ m ih => exact ih.right (right_change_relation m fun x _ y _ => le x y)
    | left _ m ih => exact ih.left (right_change_relation m fun x _ y _ => le x y)
  exact run.elim (fun s => .inl (lift s)) (fun s => .inr (lift s))

theorem UpToReverse.term {P Q : List α} (run : UpToReverse e P Q)
    (sym : ∀a b,e a b=true → e b a=true) {h : α} (ok : TerminalRepair e Q h) : TerminalRepair e P h := by
  have prepend {X : List α} (r : Reach e P X) (t : TerminalRepair e X h) : TerminalRepair e P h := by
    obtain ⟨U,V,m,perm,cost,legal,z,tip,touch⟩ := t
    exact ⟨U,V,tailReach r m,perm,cost,legal,z,tip,touch⟩
  rcases run with s|s
  · exact prepend s ok
  · exact prepend s (TerminalRepair.flip sym (by simpa using ok))

private theorem regular_data (g : Frame α ι e) {P Q : List α} (run : UpToReverse e P Q)
    (leg : EdgeChain e P) : Q.Perm P ∧ EdgeChain e Q := by
  rcases run with s|s
  · exact ⟨reach_perm s,reach_path g.symm leg s⟩
  · have lq := reach_path g.symm leg s
    exact ⟨(List.reverse_perm _).symm.trans (reach_perm s),
      (List.chain'_reverse.mp lq).imp (fun _ _ h => g.symm _ _ h)⟩

/-- The stopped arm meets the partner block only at its root. Every
reachable moving endpoint lies in another block. -/
theorem arm_trap_size [Finite ι] (g : Frame α ι e) (B : Rim e g.mate) (simple : g.simplePorts)
    {K S : List α} (hs : S.head?=some (B.f 2)) (len : 2≤S.length)
    (nd : ((K++farArc B)++S).Nodup) (leg : EdgeChain e S) (trapped : ¬CanGrowRight e S) :
    (∀i, B.f i∈S ↔ i=2) ∧
    (∀c∈g.tipBlocks S,c≠g.block (B.f 2) ∧ FourIn g S c) ∧
    (∃i, ∃ w : (g.quotientGraph.induce (g.tipBlocks S)).Walk i i, w.IsCycle) ∧
    4*Nat.card (g.tipBlocks S)+2≤S.length ∧ 4*g.quotientGraph.girth+2≤S.length := by
  have root := CubicTrap.PentagonFactor.head_mem hs
  have data (i : Fin 5) : B.f i∈S ↔ i=2 := by
    constructor
    · intro mem
      by_contra n
      have part : B.f i∈farArc B := by
        have tab : i=3 ∨ i=4 ∨ i=0 ∨ i=1 := by omega
        rcases tab with h|h|h|h <;> subst i <;> simp [farArc]
      exact (List.nodup_append.mp nd).2.2 (List.mem_append_right K part) mem
    · rintro rfl; exact root
  have nds := (List.nodup_append.mp nd).2.1
  have apart (c) (atC : c∈g.tipBlocks S) : c≠g.block (B.f 2) := by
    intro eqv
    obtain ⟨T,z,run,tail,block⟩ := atC
    have perm := reach_perm run.reach
    obtain ⟨i,rfl⟩ := CubicTrap.PentagonFactor.rim_surject g B
      (block.trans (eqv.trans (CubicTrap.PentagonFactor.rim_blocks g B 2)))
    have iz := (data i).mp (perm.mem_iff.mp (List.mem_of_getLast? tail))
    subst i
    apply CubicTrap.PentagonFactor.ends_separate (perm.nodup_iff.mpr nds)
      (by rw [perm.length_eq]; exact len) (run.head.trans hs) tail rfl
  have rich (c) (atC : c∈g.tipBlocks S) := four_in_trapped_block g hs nds leg trapped atC (apart c atC)
  have one := rooted_full_block g hs nds leg trapped apart
  have size := CubicTrap.PentagonFactor.dense_size_plus g S (B.f 2) root apart rich one
  obtain ⟨cycle,girth⟩ := (extend_or_quotient_cycle g simple nds leg len).resolve_left trapped
  exact ⟨data,fun c hc => ⟨apart c hc,rich c hc⟩,cycle,size,by omega⟩

/-- Starting at a mate traversal, protected rotations either lead to a
repair, or sweep a suffix of the opposite arm into a rooted nongrowing
arm with a quotient cycle and a lower bound determined by the girth. -/
theorem arc_descent_or_repair [Finite ι] (g : Frame α ι e) (B : Rim e g.mate) (simple : g.simplePorts)
    (k : α → α → Bool) (allow : ∀z,z∉farArc B → ∀x,x∉farArc B → e z x=true → k z x=true)
    (le : ∀x y,k x y=true → e x y=true) (L F : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (ld : L.getLast?=some (g.mate (B.f 3)))
    (root : F.head?=some (B.f 2)) (len : 2≤F.length) (nd : ((L++farArc B)++F).Nodup)
    (legal : EdgeChain e ((L++farArc B)++F)) (sup : ∀v,v∈((L++farArc B)++F) ↔ v≠h) :
    TerminalRepair e ((L++farArc B)++F) h ∨ ∃ K S : List α,
      K <:+ L ∧ K.getLast?=some (g.mate (B.f 3)) ∧ S.head?=some (B.f 2) ∧
      (∀v∈F,v∈S) ∧ UpToReverse k ((L++farArc B)++F) ((K++farArc B)++S) ∧
      ¬CanGrowRight e S ∧ (∀i, B.f i∈S ↔ i=2) ∧
      (∀c∈g.tipBlocks S,c≠g.block (B.f 2) ∧ FourIn g S c) ∧
      (∃i, ∃ w : (g.quotientGraph.induce (g.tipBlocks S)).Walk i i, w.IsCycle) ∧
      4*Nat.card (g.tipBlocks S)+2≤S.length ∧ 4*g.quotientGraph.girth+2≤S.length := by
  obtain ⟨K,S,suffix,kl,hs,inc,long,run,stop⟩ :=
    buffer_descent_guarded e k L (farArc B) F allow ld root nd sup
  have real := run.forget le
  obtain ⟨perm,lg⟩ := regular_data g real legal
  have ndq := perm.nodup_iff.mpr nd
  have sz := len.trans long
  rcases stop with stuck|⟨z,tail,exit⟩
  · exact .inr ⟨K,S,suffix,kl,hs,inc,run,stuck,
      arm_trap_size g B simple hs sz ndq (List.chain'_append.mp lg).2.1 stuck⟩
  · have noHole : h∉S := fun mem => (sup h).mp
        (perm.mem_iff.mp (List.mem_append_right _ mem)) rfl
    exact .inl (real.term g.symm (arc_boundary_repair g B K S hole kl hs tail sz ndq lg noHole exit))

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.arc_descent_or_repair
