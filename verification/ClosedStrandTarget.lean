import RootGirthDensity
import RootStrandRepair

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.last_exc from PentFourExit
open private CubicTrap.Alternating.peel_uses from LadderDegree
variable {α ι : Type} {e : α → α → Bool}

/- Consecutive rim joins and two excursions with rim-adjacent ends
form a five-vertex traversal of the rim in one of its two directions. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem closes_table : ∀k a b c : Fin 5, [k,a,b,c,0].Nodup →
    (a=k-1 ∨ a=k+1) → (b=a-1 ∨ b=a+1) → (c=b-1 ∨ c=b+1) →
    (0=c-1 ∨ 0=c+1) → (k=(0:Fin 5)-1 ∨ k=(0:Fin 5)+1) := by decide

/-- In the pairing consisting of two closed exterior excursions, the
root-linked port is reachable as a hole-exposing cut without spending an
exchange to rearrange the saturated pentagon. If the full terminal rule
fails, its peeled root-side prefix is trapped, at least 4γ−1 vertices long,
and has a cycle among its possible moving-end blocks. -/
theorem closed_strand_target [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (B : Rim e g.mate) (k a b c : Fin 5) (A X Y : List α) (h : α)
    (ports : [k,a,b,c,0].Nodup) (ka : a=k-1 ∨ a=k+1) (ab : b=a-1 ∨ b=a+1)
    (bc : c=b-1 ∨ c=b+1) (cd : 0=c-1 ∨ 0=c+1) (ak : A.getLast?=some (B.f k))
    (touch : e (g.mate (B.f k)) h=true) :
    let D := excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f c) Y (B.f 0)
    let P := A++D
    P.Nodup → P.Chain' (fun x y => e x y=true) → (∀v,v≠h → v∈P) →
    Uses P (B.f k) (g.mate (B.f k)) →
    ∃W, A=W++[B.f k] ∧ W.getLast?=some (g.mate (B.f k)) ∧
      (TerminalRepair e P h ∨
        (¬CanGrowRight e W.reverse ∧ 4*g.quotientGraph.girth≤W.length+1 ∧
         ∃i, ∃q : (g.quotientGraph.induce (g.tipBlocks W.reverse)).Walk i i,q.IsCycle)) := by
  intro D P nd leg sup used
  obtain ⟨W,hW,wx⟩ := root_strand_attachment g B A X Y k a b c 0 ak nd used
  have shape : P=W++B.f k::D := by simp [P,hW]
  have dz : D.getLast?=some (B.f 0) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
    exact CubicTrap.PentagonFactor.last_exc ..
  have close : e (B.f 0) (B.f k)=true := by
    rcases closes_table k a b c ports ka ab bc cd with eqv|eqv
    · exact (B.adj _ _).mpr (.inl (congrArg B.f eqv))
    · exact (B.adj _ _).mpr (.inr (.inl (congrArg B.f eqv)))
  refine ⟨W,hW,wx,?_⟩
  by_cases ok : TerminalRepair e P h
  · exact .inl ok
  right
  have stuck : ¬CanGrowRight e W.reverse := by
    intro grown
    apply ok
    rw [shape]
    exact root_strand_growth_repair g.symm W D _ _ _ h wx dz close touch (shape ▸ nd) (shape ▸ leg)
      (fun v nh => shape ▸ sup v nh) grown
  have sz : 2≤W.length := by
    cases W with
    | nil => contradiction
    | cons v tail => cases tail with
      | cons => simp
      | nil =>
        have ww : v=g.mate (B.f k) := by simpa using wx
        have head : P.head?=some (g.mate (B.f k)) := by simp [shape,ww]
        exact (ok (.exposed leg (.inl head) touch)).elim
  have wl := (List.chain'_append.mp (shape ▸ leg)).1
  obtain ⟨cyc,low⟩ := rooted_girth_obstruction g simple (by simpa using wx : W.reverse.head?=_)
    (List.nodup_reverse.mpr (List.nodup_append.mp (shape ▸ nd)).1)
    (List.chain'_reverse.mpr (wl.imp (fun x y xy => g.symm x y xy))) (by simpa using sz) stuck
  exact ⟨stuck,by simpa using low,cyc⟩

private theorem guarded_chain [DecidableEq α] (u v : α) {T : List α}
    (leg : T.Chain' (fun x y => e x y=true)) (unused : ¬Uses T u v) :
    T.Chain' (fun x y => withoutEdge e u v x y=true) := by
  induction T with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y t =>
      obtain ⟨ed,tail⟩ := List.chain'_cons.mp leg
      refine List.chain'_cons.mpr ⟨?_,ih tail (fun hit => unused ((CubicTrap.Alternating.peel_uses ..).mpr (.inr hit)))⟩
      simp only [withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
      intro equal
      have edgesame : s(u,v)=s(x,y) := equal.symm.trans (Sym2.eq_swap ..)
      exact unused (by
        apply (CubicTrap.Alternating.peel_uses ..).mpr
        exact .inl (Sym2.eq_iff.mp edgesame))

private theorem clear_rim [DecidableEq α] (g : Frame α ι e) (u x y : α)
    (adj : e x y=true) (different : y≠g.mate x) :
    withoutEdge e u (g.mate u) x y=true := by
  simp only [withoutEdge,adj,Bool.true_and,decide_eq_true_eq]
  rintro eqv
  rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact different (g.invol _).symm
  · exact different rfl

/-- The same root-linked repair keeps a given matching edge unused in every
preliminary rotation when the peeled prefix grows with that chord forbidden. -/
theorem guarded_closed_strand_target [DecidableEq α] (g : Frame α ι e) (B : Rim e g.mate)
    (k a b c : Fin 5) (A X Y : List α) (h u : α)
    (ports : [k,a,b,c,0].Nodup) (ka : a=k-1 ∨ a=k+1) (ab : b=a-1 ∨ b=a+1)
    (bc : c=b-1 ∨ c=b+1) (cd : 0=c-1 ∨ 0=c+1) (ak : A.getLast?=some (B.f k))
    (touch : e (g.mate (B.f k)) h=true) :
    let D := excursion g.mate (B.f a) X (B.f b)++excursion g.mate (B.f c) Y (B.f 0)
    let P := A++D
    P.Nodup → P.Chain' (fun x y => e x y=true) → (∀v,v∈P ↔ v≠h) →
    Uses P (B.f k) (g.mate (B.f k)) → ¬Uses P u (g.mate u) →
    ∃ W, A=W++[B.f k] ∧ W.getLast?=some (g.mate (B.f k)) ∧
      (CanGrowRight (withoutEdge e u (g.mate u)) W.reverse →
        ∃ U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T u (g.mate u)) P U ∧
          U.Perm V ∧ AtMost 2 U V ∧ V.Chain' (fun x y => withoutEdge e u (g.mate u) x y=true) ∧
          ∃v, IsEnd V v ∧ e v h=true) := by
  intro D P nd leg sup used unused
  obtain ⟨W,hW,wx⟩ := root_strand_attachment g B A X Y k a b c 0 ak nd used
  have shape : P=W++B.f k::D := by simp [P,hW]
  have dz : D.getLast?=some (B.f 0) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [excursion])]
    exact CubicTrap.PentagonFactor.last_exc ..
  have close : e (B.f 0) (B.f k)=true := by
    rcases closes_table k a b c ports ka ab bc cd with eqv|eqv
    · exact (B.adj _ _).mpr (.inl (congrArg B.f eqv))
    · exact (B.adj _ _).mpr (.inr (.inl (congrArg B.f eqv)))
  have no : h≠g.mate (g.mate (B.f k)) := by
    rw [g.invol]; exact ((sup _).mp (uses_mem used)).symm
  refine ⟨W,hW,wx,?_⟩
  rw [shape]
  exact fun grow => protected_root_strand_repair u (g.mate u) W D _ _ _ h g.symm wx dz (shape ▸ unused)
    (clear_rim g u _ _ close (B.external 0 k).symm) (clear_rim g u _ _ touch no) (shape ▸ nd)
    (shape ▸ guarded_chain u (g.mate u) leg unused) (fun v nh => shape ▸ (sup v).mpr nh) grow

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.closed_strand_target
#print axioms CubicTrap.PentagonFactor.guarded_closed_strand_target
