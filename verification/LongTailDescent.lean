import FourGateTargets
import ClosedStrandTarget
import FrontCloseBound
import ArmInsertion
import RotationProduct
import SwitchNormal

namespace CubicTrap.PentagonFactor.LongTail
open Posa PosaExchange Alternating SharpRepair RootMoves
open CubicTrap.HaarPentagon CubicTrap.SwitchGeometry CubicTrap.PentEscape
open private CubicTrap.PentagonFactor.guarded_chain CubicTrap.PentagonFactor.clear_rim from ClosedStrandTarget
open private CubicTrap.PentagonFactor.SaturatedRouting.center from FourGateTargets
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation

variable {α : Type} {k : α → α → Bool}

/-- In the full order `A.reverse ++ B`, the left tip has a chord
to the last vertex of the prefix. The residual tail is exactly `B`. -/
def Contact (k : α → α → Bool) (A : List α) : Prop :=
  3 ≤ A.length ∧ ∃ c a, A.head? = some c ∧ A.getLast? = some a ∧ k a c = true

def TailLength (k : α → α → Bool) (P : List α) (n : ℕ) : Prop :=
  ∃ A B, Reach k P (A.reverse ++ B) ∧ Contact k A ∧ B.length = n

/-- A rotated prefix tip hitting the strict tail produces a strictly shorter
tail in a physically reachable full ordering. -/
theorem strict_descent {A B U : List α} {z q : α}
    (size : 3 ≤ A.length) (run : Rooted k A U) (tip : U.getLast? = some z)
    (mem : q ∈ B) (chord : k z q = true) :
    ∃ A' B', Reach k (A.reverse ++ B) (A'.reverse ++ B') ∧ Contact k A' ∧
      B'.length < B.length ∧ B'.IsSuffix B ∧ Rooted k (B.reverse ++ A) (B'.reverse ++ A') := by
  obtain ⟨D, T, rfl⟩ := List.append_of_mem mem
  have perm := (reach_perm run.reach).length_eq
  have un : U ≠ [] := by rintro rfl; simp at tip
  let A' := ([q] ++ D.reverse) ++ U
  have eqv : A'.reverse ++ T = U.reverse ++ (D ++ q :: T) := by
    simp [A',List.append_assoc]
  refine ⟨A', T, eqv ▸ ?_, ⟨?_,q,z,?_,?_,chord⟩, ?_⟩
  · simpa using join_rooted_arms A [] (D ++ q :: T) U (D ++ q :: T) run (.refl : Rooted k _ _)
  · simp [A']; omega
  · simp [A']
  · exact (List.getLast?_append_of_ne_nil _ un).trans tip
  · refine ⟨by simp; omega, ⟨D ++ [q], by simp⟩, ?_⟩
    simpa [A', List.reverse_append, List.append_assoc] using
      (rooted_prefix (D ++ q :: T).reverse run)

/-- Tail-length minimization controls all rooted rotations of the whole prefix,
including arbitrary changes of the initial left tip. -/
theorem minimal_contact {P : List α} (seed : ∃ n, TailLength k P n) :
    ∃ A B, Reach k P (A.reverse ++ B) ∧ Contact k A ∧ AvoidsPrefix k A B ∧
      ∀ n, TailLength k P n → B.length ≤ n := by
  classical
  obtain ⟨A,B,access,cut,bn⟩ := Nat.find_spec seed
  have low (n) (w : TailLength k P n) : B.length ≤ n := bn ▸ Nat.find_min' seed w
  refine ⟨A,B,access,cut,?_,low⟩
  intro U z run tip q mem
  by_contra none
  have arc : k z q = true := by cases hv : k z q <;> simp_all
  obtain ⟨A', B', access', cut', decrease, _, _⟩ := strict_descent cut.1 run tip mem arc
  exact (Nat.not_le_of_lt decrease)
    (low B'.length ⟨A', B', tailReach access access', cut', rfl⟩)

/-- Repeated strict descent can be carried out with the opposite endpoint
fixed. The final tail is a literal suffix of the original one. -/
theorem descend_fixed_end (A B : List α) (cut : Contact k A) :
    ∃ A' B', Rooted k (B.reverse ++ A) (B'.reverse ++ A') ∧
      B'.IsSuffix B ∧ Contact k A' ∧ AvoidsPrefix k A' B' := by
  classical
  by_cases quiet : AvoidsPrefix k A B
  · exact ⟨A,B,.refl, List.suffix_refl _, cut, quiet⟩
  · unfold AvoidsPrefix at quiet
    push_neg at quiet
    obtain ⟨U,z,run,tip,q,mem,arc⟩ := quiet
    obtain ⟨C,D,_,cc,dec,suf,first⟩ := strict_descent cut.1 run tip mem (by
      cases hv : k z q <;> simp_all)
    obtain ⟨A',B',rest,last,final,nohit⟩ := descend_fixed_end C D cc
    exact ⟨A',B',first.trans rest,last.trans suf,final,nohit⟩
termination_by B.length

/-- A return chord reaches strictly before the first pivot in a single
ordering attainable by moving the opposite endpoint. -/
def ReturnChord (k : α → α → Bool) (A B : List α) : Prop :=
  ∃ V w q, Rooted k B V ∧ V.getLast? = some w ∧ q ∈ A.tail ∧ k w q = true

private theorem excludes_root (sym : ∀ x y, k x y = true → k y x = true) (sub : Subcubic k)
    {A B V : List α} {c a w : α} (nd : (A.reverse ++ B).Nodup)
    (legal : EdgeChain k (A.reverse ++ B))
    (leftSize : 3 ≤ A.length) (rightSize : 2 ≤ B.length)
    (ac : A.head? = some c) (atip : A.getLast? = some a) (chord : k a c = true)
    (run : Rooted k B V) (tip : V.getLast? = some w) : k w c = false := by
  obtain ⟨A, rfl⟩ := List.head?_eq_some_iff.mp ac
  obtain ⟨b,d,W,rfl⟩ : ∃ b d W, A = b :: d :: W := by
    cases A with
    | nil => simp at leftSize
    | cons b A =>
      cases A with
      | nil => simp at leftSize
      | cons d W => exact ⟨b,d,W,rfl⟩
  obtain ⟨s,t,X,rfl⟩ : ∃ s t X, B = s :: t :: X := by
    cases B with
    | nil => simp at rightSize
    | cons s B =>
      cases B with
      | nil => simp at rightSize
      | cons t X => exact ⟨s,t,X,rfl⟩
  have ndL := List.nodup_append.mp nd
  have ca := List.nodup_reverse.mp ndL.1
  have am : a ∈ d :: W := List.mem_of_getLast? (by simpa using atip)
  have wm := (reach_perm run.reach).mem_iff.mp (List.mem_of_getLast? tip)
  have split := List.chain'_append.mp legal
  have cb : k c b = true := (List.chain'_cons.mp
    ((List.chain'_reverse.mp split.1).imp (fun _ _ edge => sym _ _ edge))).1
  have cs : k c s = true := split.2.2 c (by simp) s (by simp)
  have ws : w ≠ s := by
    have vh : V.head? = some s := run.head.trans rfl
    obtain ⟨Y,rfl⟩ := List.head?_eq_some_iff.mp vh
    have len := (reach_perm run.reach).length_eq
    have yn : Y ≠ [] := by rintro rfl; simp at len
    have ym : w ∈ Y := List.mem_of_getLast? (by
      have last : ([s] ++ Y).getLast? = some w := tip
      rwa [List.getLast?_append_of_ne_nil _ yn] at last)
    rintro rfl
    exact (List.nodup_cons.mp ((reach_perm run.reach).nodup_iff.mpr ndL.2.1)).1 ym
  have different {x y} (hx : x ∈ c :: b :: d :: W) (hy : y ∈ s :: t :: X) : x ≠ y := by
    rintro rfl; exact ndL.2.2 (List.mem_reverse.mpr hx) hy
  have ab : a ≠ b := by rintro rfl; exact (List.nodup_cons.mp (List.nodup_cons.mp ca).2).1 am
  have am' : a ∈ c :: b :: d :: W := .tail c (.tail b am)
  have bm : b ∈ c :: b :: d :: W := .tail c (.head _)
  have sm : s ∈ s :: t :: X := .head _
  cases hw : k w c with
  | false => rfl
  | true =>
    rcases sub c a b s w (sym _ _ chord) cb cs (sym _ _ hw) with h|h|h|h|h|h
    · exact (ab h).elim
    · exact (different am' sm h).elim
    · exact (different am' wm h).elim
    · exact (different bm sm h).elim
    · exact (different bm wm h).elim
    · exact (ws h.symm).elim

/-- At a quiet cut, either the opposite arm supplies a simultaneous
strict return chord, or both arms are independent in the full rotation
component. -/
theorem return_or_product (sym : ∀ x y, k x y = true → k y x = true) (sub : Subcubic k)
    {A B : List α} (nd : (A.reverse ++ B).Nodup) (legal : EdgeChain k (A.reverse ++ B))
    (cut : Contact k A) (long : 2 ≤ B.length) (quiet : AvoidsPrefix k A B) :
    ReturnChord k A B ∨ (AvoidsPrefix k B A ∧ ∀ T, Reach k (A.reverse ++ B) T ↔
      ∃ U V, Rooted k A U ∧ Rooted k B V ∧ T = U.reverse ++ V) := by
  classical
  by_cases ret : ReturnChord k A B
  · exact .inl ret
  right
  obtain ⟨sz,c,a,ac,atip,chord⟩ := cut
  have avoid : AvoidsPrefix k B A := by
    intro V w run tip q mem
    by_cases eq : q = c
    · subst q; exact excludes_root sym sub nd legal sz long ac atip chord run tip
    have tail : q ∈ A.tail := by
      obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp ac
      exact (List.mem_cons.mp mem).resolve_left eq
    cases hw : k w q with
    | false => rfl
    | true => exact (ret ⟨V,w,q,run,tip,tail,hw⟩).elim
  refine ⟨avoid, fun T => ?_⟩
  simpa using rotation_product A [] B (by rintro rfl; simp at sz) (by rintro rfl; simp at long)
    (by simpa using quiet) (by simpa using avoid) T

/-- A physically reachable endpoint from which the omitted vertex can be appended. -/
def Exposes (k : α → α → Bool) (P : List α) (h : α) : Prop :=
  ∃ Q z, Reach k P Q ∧ IsEnd Q z ∧ k z h = true

/-- The product branch describes every rotation from the terminal cut. -/
def Independent (k : α → α → Bool) (A B : List α) : Prop :=
  AvoidsPrefix k A B ∧ AvoidsPrefix k B A ∧ ∀ T, Reach k (A.reverse ++ B) T ↔
    ∃ U V, Rooted k A U ∧ Rooted k B V ∧ T = U.reverse ++ V

/-- From any contact, fixing the opposite physical endpoint suffices to
reach a cut of the original suffix with an extension, a simultaneous strict return,
or an exact product with at least two vertices on the tail. -/
theorem protected_tail_alternatives
    (sym : ∀ x y, k x y = true → k y x = true) (ir : ∀ x, k x x = false)
    (sub : Subcubic k) (degree : ∀ v, ∃ x y, x ≠ y ∧ k v x = true ∧ k v y = true)
    {A B : List α} {h : α} (cut : Contact k A) (nd : (A.reverse ++ B).Nodup)
    (legal : EdgeChain k (A.reverse ++ B)) (span : ∀ x, x ≠ h → x ∈ A.reverse ++ B) :
    ∃ C T, Rooted k (B.reverse ++ A) (T.reverse ++ C) ∧ T.IsSuffix B ∧
      Contact k C ∧ AvoidsPrefix k C T ∧ (Exposes k (C.reverse ++ T) h ∨
      ReturnChord k C T ∨ 2 ≤ T.length ∧ Independent k C T) := by
  classical
  obtain ⟨C,T,run,suffix,cc,quiet⟩ := descend_fixed_end A B cut
  refine ⟨C,T,run,suffix,cc,quiet,?_⟩
  have physical : Reach k (A.reverse ++ B) (C.reverse ++ T) := by
    simpa only [List.reverse_append,List.reverse_reverse] using
      CubicTrap.PentagonFactor.flip_reach run.reach
  have perm := reach_perm physical
  have now := reach_path sym legal physical
  have all (x) (hx : x ≠ h) := perm.mem_iff.mpr (span x hx)
  rcases T with _ | ⟨s,T⟩
  · left
    obtain ⟨_,c,a,hc,ha,arc⟩ := cc
    obtain ⟨x,_,_,hx,_⟩ := degree h
    have diff : x ≠ h := by rintro rfl; simp [ir] at hx
    have xm : x ∈ C.reverse := by simpa using all x diff
    obtain ⟨Q,n,_,turns,ending⟩ := closed_expose_bounded
      (by simpa using now : EdgeChain k C.reverse) (by simpa using ha : C.reverse.head? = some a)
      (by simpa using hc : C.reverse.getLast? = some c) (sym _ _ arc) xm
    exact ⟨Q,x,by simpa using turns.reach,ending,sym _ _ hx⟩
  rcases T with _ | ⟨t,R⟩
  · obtain ⟨_,c,a,hc,_,_⟩ := cc
    obtain ⟨x,y,distinct,sx,sy⟩ := degree s
    obtain ⟨z,zc,sz⟩ : ∃ z, z ≠ c ∧ k s z = true := by
      by_cases xc : x = c
      · exact ⟨y,fun yc => distinct (xc.trans yc.symm),sy⟩
      · exact ⟨x,xc,sx⟩
    by_cases hole : z = h
    · exact .inl ⟨_,s,.start,.inr (by simp),hole ▸ sz⟩
    have never : z ≠ s := by rintro rfl; simp [ir] at sz
    have zx : z ∈ C := by simpa [never] using all z hole
    obtain ⟨S,rfl⟩ := List.head?_eq_some_iff.mp hc
    exact .inr (.inl ⟨[s],s,z,.refl,rfl,(List.mem_cons.mp zx).resolve_left zc,sz⟩)
  · have long : 2 ≤ (s :: t :: R).length := by simp
    rcases return_or_product sym sub (perm.nodup_iff.mpr nd) now cc long quiet with ret|⟨apart,prod⟩
    · exact .inr (.inl ret)
    · exact .inr (.inr ⟨long,quiet,apart,prod⟩)

/-- Specialization to a pentagon factor with the designated matching edge
unused throughout the rooted descent. -/
theorem frame_tail_alternatives [DecidableEq α] {ι : Type} {e : α → α → Bool}
    (g : Frame α ι e) (f h : α) (A B : List α)
    (cut : Contact (withoutEdge e f (g.mate f)) A) (nd : (A.reverse ++ B).Nodup)
    (legal : EdgeChain e (A.reverse ++ B)) (safe : ¬Uses (A.reverse ++ B) f (g.mate f))
    (span : ∀ x, x ≠ h → x ∈ A.reverse ++ B) :
    let K := withoutEdge e f (g.mate f)
    ∃ C T, Rooted K (B.reverse ++ A) (T.reverse ++ C) ∧ T.IsSuffix B ∧
      Contact K C ∧ AvoidsPrefix K C T ∧ (Exposes K (C.reverse ++ T) h ∨
      ReturnChord K C T ∨ 2 ≤ T.length ∧ Independent K C T) := by
  let K := withoutEdge e f (g.mate f)
  have small {v x} : K v x = true → e v x = true := withoutEdge_le _ _ _
  apply protected_tail_alternatives (k := K) _ _ _ _ cut nd
    (CubicTrap.PentagonFactor.guarded_chain _ _ legal safe) span
  · intro x y live
    simp only [K,withoutEdge,Bool.and_eq_true,decide_eq_true_eq] at live ⊢
    exact ⟨g.symm _ _ live.1, fun eqv => live.2 ((Sym2.eq_swap ..).trans eqv)⟩
  · intro x; simp [K,withoutEdge,g.loopless]
  · intro v a b c d va vb vc vd
    exact frame_subcubic g v a b c d (small va) (small vb) (small vc) (small vd)
  · intro v
    let F := frameRim g v
    have mid : F.f 0 = v := CubicTrap.PentagonFactor.SaturatedRouting.center g _
    rw [← mid]
    refine ⟨F.f 1,F.f 4,fun eqv => (by decide : (1 : Fin 5) ≠ 4) (F.f.injective eqv),?_,?_⟩
    · exact CubicTrap.PentagonFactor.clear_rim g _ _ _
        ((F.adj 0 _).mpr (.inr (.inl rfl))) (Ne.symm (F.external 0 1))
    · exact CubicTrap.PentagonFactor.clear_rim g _ _ _
        ((F.adj 0 _).mpr (.inl rfl)) (Ne.symm (F.external 0 4))

end CubicTrap.PentagonFactor.LongTail
#print axioms CubicTrap.PentagonFactor.LongTail.minimal_contact
#print axioms CubicTrap.PentagonFactor.LongTail.descend_fixed_end
#print axioms CubicTrap.PentagonFactor.LongTail.return_or_product
#print axioms CubicTrap.PentagonFactor.LongTail.protected_tail_alternatives
#print axioms CubicTrap.PentagonFactor.LongTail.frame_tail_alternatives
