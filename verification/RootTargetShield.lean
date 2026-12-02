import ClosedStrandTarget
import CycleContact

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private flip_reach from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- The prefix rotations must keep the shield, but the contact that
reattaches the cycle may be any edge of the original graph. -/
theorem mixed_root_strand_target [DecidableEq α] (a b : α) (W C : List α) (w k z h : α)
    (sym : ∀x y,e x y=true → e y x=true) (root : W.getLast?=some w)
    (start : C.head?=some k) (last : C.getLast?=some z) (closes : e z k=true) (touch : e w h=true)
    (nd : (W++C).Nodup) (leg : EdgeChain e (W++C)) (unused : ¬Uses (W++C) a b)
    (sup : ∀v,v≠h → v∈W++C)
    (grow : ∃Q t x, Rooted (withoutEdge e a b) W.reverse Q ∧ Q.getLast?=some t ∧ x∉W ∧ e t x=true) :
    ∃U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T a b) (W++C) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ∃v, IsEnd V v ∧ e v h=true := by
  obtain ⟨Q,t,x,run,tip,fresh,contact⟩ := grow
  let T := C.reverse++Q
  have reach : Reach (withoutEdge e a b) (W++C) T.reverse := by
    simpa only [T,List.reverse_append,List.reverse_reverse] using flip_reach (rooted_prefix C.reverse run).reach
  have path := shielded_trace unused reach
  have rp := path.reach
  have lg := reach_path sym leg rp
  have sz := (reach_perm rp).nodup_iff.mpr nd
  by_cases hole : x=h
  · have qne : Q≠[] := by rintro rfl; simp at tip
    have tt : T.getLast?=some t := (List.getLast?_append_of_ne_nil _ qne).trans tip
    exact ⟨T.reverse,T.reverse,path,.refl _,⟨edges T.reverse,0,0,by simp,by simp,by simp,by simp⟩,lg,t,.inl
      (by simpa using tt),hole ▸ contact⟩
  have inC := (List.mem_append.mp (sup x hole)).resolve_left fresh
  have qh : Q.head?=some w := run.head.trans (by simpa using root)
  have orig : EdgeChain e T := (List.chain'_reverse.mp lg).imp (fun x y yx => sym y x yx)
  obtain ⟨D,_,pm,cost,good⟩ := rehang_cycle sym start last closes qh tip (List.nodup_reverse.mp sz)
    orig ⟨x,inC,contact⟩
  have hd : (Q++D).head?=some w := by simp [List.head?_append,qh]
  exact ⟨_,(Q++D).reverse,path,(List.reverse_perm _).trans (pm.trans (List.reverse_perm _).symm),
    by simpa only [AtMost,reverse_edges] using cost,
    List.chain'_reverse.mpr (good.imp (fun x y xy => sym _ _ xy)),w,.inr (by simpa using hd),touch⟩

/-- If one endpoint of the protected edge is outside the prefix, all its
internal rotations are automatically protected. A prefix shorter than
4γ−1 then gives a certified repair even with the shield. -/
theorem short_separated_root_target [DecidableEq α] [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (a b : α) (W C : List α) (w k z h : α) (root : W.getLast?=some w)
    (start : C.head?=some k) (last : C.getLast?=some z) (closes : e z k=true) (touch : e w h=true)
    (nd : (W++C).Nodup) (leg : EdgeChain e (W++C)) (unused : ¬Uses (W++C) a b)
    (spans : ∀v,v≠h → v∈W++C) (separate : a∉W ∨ b∉W) (short : W.length+1<4*g.quotientGraph.girth) :
    ∃U V, HaarPentagon.GuardedTurns e (fun T => ¬Uses T a b) (W++C) U ∧
      U.Perm V ∧ AtMost 2 U V ∧ EdgeChain e V ∧ ∃v, IsEnd V v ∧ e v h=true := by
  by_cases size : 2≤W.length
  · have wl := (List.chain'_append.mp leg).1
    have grow : CanGrowRight e W.reverse := by
      by_contra bad
      have obs := (rooted_girth_obstruction g simple (by simpa using root : W.reverse.head?=_)
        (List.nodup_reverse.mpr (List.nodup_append.mp nd).1)
        (List.chain'_reverse.mpr (wl.imp (fun x y ed => g.symm x y ed))) (by simpa using size) bad).2
      exact Nat.not_lt_of_ge (by simpa using obs) short
    obtain ⟨Q,t,x,run,tip,fresh,hit⟩ := grow
    refine mixed_root_strand_target a b W C w k z h g.symm root start last closes touch nd leg unused spans
      ⟨Q,t,x,run.change_relation ?_,tip,by simpa using fresh,hit⟩
    intro u hu v hv ed
    simp only [List.mem_reverse] at hu hv
    simp only [withoutEdge,ed,Bool.true_and,decide_eq_true_eq]
    rintro eqv
    rcases Sym2.eq_iff.mp eqv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact separate.elim (· (by assumption)) (· (by assumption))
  · cases W with
    | nil => contradiction
    | cons x l =>
      cases l with
      | cons => simp at size
      | nil =>
        have same : x=w := by simpa using root
        exact ⟨[x]++C,[x]++C,.refl,.refl _,⟨edges ([x]++C),0,0,by simp,by simp,by simp,by simp⟩,
          leg,w,.inl (by simp [same]),touch⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.short_separated_root_target
