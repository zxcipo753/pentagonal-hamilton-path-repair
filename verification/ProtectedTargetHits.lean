import FourGateTargets
import ProtectedArm
namespace CubicTrap.PentagonFactor.SaturatedRouting
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open CubicTrap.HaarPentagon
open private CubicTrap.PentagonFactor.SaturatedRouting.last_pair
  CubicTrap.PentagonFactor.SaturatedRouting.lift_change
  CubicTrap.PentagonFactor.SaturatedRouting.lift_move from SaturatedGates
open private CubicTrap.PentagonFactor.SaturatedRouting.center from FourGateTargets
variable {α ι : Type} {e : α → α → Bool}

/-- One matching-preserving exchange, followed by at most n rotations,
all with the protected far matching edge absent. Both witnesses are
constructed from the same path in the chord-deleted rotation graph. -/
def ProtectedFinish (g : Frame α ι e) (B : Rim e g.mate) (P : List α) (h : α) (n : ℕ) : Prop :=
  ∃ Q, P.Perm Q ∧ AtMost 2 P Q ∧ EdgeChain e Q ∧ matchingEdges g.mate P=matchingEdges g.mate Q ∧
    ¬Uses Q (B.f 4) (g.mate (B.f 4)) ∧ ∃j≤n, ∃ T y, Rotations e j Q T ∧
      GuardedTurns e (fun U => ¬Uses U (B.f 4) (g.mate (B.f 4))) Q T ∧ T.getLast?=some y ∧ e y h=true

private theorem eraseRestriction {k : α → α → Bool} {P Q : List α} {n : ℕ}
    (run : Rotations k n P Q) (allow : ∀x y,k x y=true → e x y=true) : Rotations e n P Q := by
  induction run with
  | start => exact .start
  | right _ mv ih => exact .right ih (right_change_relation mv (fun z _ x _ => allow z x))
  | left _ mv ih => exact .left ih (right_change_relation mv (fun z _ x _ => allow z x))

private theorem nearby (g : Frame α ι e) {x y : α} (hit : RingNear g x y) : e y x=true := by
  have r := (frameRim g x).adj 0 y
  rw [CubicTrap.PentagonFactor.SaturatedRouting.center] at r
  exact g.symm _ _ (r.mpr (hit.imp_right Or.inl))

theorem guarded_mate_contacts (g : Frame α ι e) (B : Rim e g.mate) (K S : List α) {h z : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (legal : EdgeChain e ((K++farArc B)++S))
    (shield : ¬Uses ((K++farArc B)++S) (B.f 4) (g.mate (B.f 4))) (access : MateAccess g S z) :
    (RingNear g h (g.mate z) → ProtectedFinish g B ((K++farArc B)++S) h 1) ∧
    (RingNear g (g.mate (B.f 3)) (g.mate z) → ProtectedFinish g B ((K++farArc B)++S) h 3) := by
  classical
  obtain ⟨Q,T,pm,head,cost,leg,sig,move,last,_⟩ := access
  let pre := K++farArc B
  let cut := withoutEdge e (B.f 4) (g.mate (B.f 4))
  have pl : pre.getLast?=some (B.f 1) := (List.getLast?_append_of_ne_nil _ (by simp [farArc])).trans rfl
  obtain ⟨co,lg,same⟩ := CubicTrap.PentagonFactor.SaturatedRouting.lift_change g
    ((B.adj 1 _).mpr (.inr (.inl rfl))) pl sh (head.trans sh) legal leg cost sig
  have marker := (marked_pair g.mate g.invol (B.f 4) (g.mate (B.f 4))).mpr rfl
  have guard : ¬Uses (pre++Q) (B.f 4) (g.mate (B.f 4)) := by
    intro use
    have had : s(B.f 4,g.mate (B.f 4))∈matchingEdges g.mate (pre++Q) := Multiset.mem_filter.mpr ⟨use,marker⟩
    rw [←same] at had
    exact shield (Multiset.mem_filter.mp had).1
  have dis : B.f 4∉S := (List.nodup_append.mp nd).2.2 (List.mem_append_right K (by simp [farArc]))
  have off {v : α} (mem : v∈Q) : v≠B.f 4 := fun eqv => dis (eqv ▸ (pm.mem_iff.mpr mem))
  have safe {x y : α} (nx : x≠B.f 4) (ny : y≠B.f 4) (ed : e x y=true) : cut x y=true :=
    withoutEdge_external e [B.f 4] (by simp) x (by simpa using nx) y (by simpa using ny) ed
  have mr : T∈rightMoves cut Q := right_change_relation move (fun _ hx _ hy => safe (off hx) (off hy))
  have init : Rotations cut 1 (pre++Q) (pre++T) :=
    .right .start (CubicTrap.PentagonFactor.SaturatedRouting.lift_move pre mr)
  have finish {n : ℕ} {V : List α} {y : α} (go : Rotations cut n (pre++Q) V)
      (tip : V.getLast?=some y) (hit : e y h=true) : ProtectedFinish g B (pre++S) h n :=
    ⟨pre++Q,pm.append_left pre,co,lg,same,guard,n,le_rfl,V,y,
      eraseRestriction go (fun _ _ h => withoutEdge_le e _ _ h),shielded_trace guard go.reach,tip,hit⟩
  constructor
  · intro hit
    exact finish init ((List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at last)).trans last) (nearby g hit)
  · intro hit
    have sub : T.Perm Q := reach_perm (.right .start move)
    have nz := off (sub.mem_iff.mp (List.mem_of_getLast? last))
    have ed := safe nz (B.external 3 4) (nearby g hit)
    have rc := safe (fun eqv => (by decide : (3:Port)≠4) (B.f.injective eqv))
      (fun eqv => (by decide : (2:Port)≠4) (B.f.injective eqv)) ((B.adj 3 _).mpr (.inl rfl))
    have th := (right_change move).1.symm.trans (head.trans sh)
    obtain ⟨V,rest,vlast⟩ := CubicTrap.PentagonFactor.SaturatedRouting.last_pair g B K T cut kl th last ed rc
    exact finish (init.trans rest) vlast ((B.adj 1 _).mpr (.inr (.inr hole.symm)))

/-- The matching edge at B₄ remains absent at every intermediate ordering
in each of the certified one- and three-rotation four-target repairs. -/
theorem four_targets_protected (g : Frame α ι e) (B C : Rim e g.mate) (K S : List α) {h : α}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3))) (sh : S.head?=some (B.f 2))
    (nd : ((K++farArc B)++S).Nodup) (legal : EdgeChain e ((K++farArc B)++S))
    (shield : ¬Uses ((K++farArc B)++S) (B.f 4) (g.mate (B.f 4)))
    (last : S.getLast?=some (C.f 0)) (sat : ∀i, Uses S (C.f i) (g.mate (C.f i))) :
    ∃ k a b c : Port, HasPairing g C S k a b c 0 ∧ [k,a,b,c,0].Nodup ∧
      ∀t, exitMask k (a,b) (c,0) t=true →
        (RingNear g h (g.mate (C.f t)) → ProtectedFinish g B ((K++farArc B)++S) h 1) ∧
        (RingNear g (g.mate (B.f 3)) (g.mate (C.f t)) → ProtectedFinish g B ((K++farArc B)++S) h 3) := by
  obtain ⟨k,a,b,c,d,pair,_,out,_⟩ := saturated_exposures g C (List.nodup_append.mp nd).2.1
    (List.chain'_append.mp legal).2.1 last sat
  exact ⟨k,a,b,c,pair,d,fun t good => guarded_mate_contacts g B K S hole kl sh nd legal shield (out t good)⟩

end CubicTrap.PentagonFactor.SaturatedRouting
#print axioms CubicTrap.PentagonFactor.SaturatedRouting.four_targets_protected
