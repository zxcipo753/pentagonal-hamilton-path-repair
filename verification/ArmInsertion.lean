import GuardedProduct
import ProtectedMateReturn
import SwitchRecut

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open CubicTrap.HaarPentagon
open private PosaExchange.join_edges PosaExchange.joins from DoubleShortcut
open private CubicTrap.SwitchGeometry.split_used from SwitchRecut
open private CubicTrap.PentagonFactor.flip_reach from PentSaturation

variable {α : Type} {e k : α → α → Bool}

private theorem move_arm (A W D E : List α) {u x a b s t : α}
    (au : A.head?=some u) (dx : D.head?=some x) (da : D.getLast?=some a) (eb : E.head?=some b)
    (ws : W.head?=some s) (wt : W.getLast?=some t) (fixed : W.Perm A)
    (same : edges W=edges A) (legW : EdgeChain e W) (legD : EdgeChain e D) (legE : EdgeChain e E)
    (as' : e a s=true) (tb : e t b=true) :
    let P:=A.reverse++(D++E); let Q:=D++W++E
    P.Perm Q ∧ AtMost 2 P Q ∧ Q.head?=some x ∧ EdgeChain e Q ∧
    (∀ z∈edges Q, z∈edges P ∨ z=s(a,s) ∨ z=s(t,b)) := by
  dsimp only
  have dn : D≠[] := by rintro rfl; simp at dx
  have wn : W≠[] := by rintro rfl; simp at ws
  have old := PosaExchange.join_edges (show A.reverse.getLast?=some u by simpa using au)
    (show (D++E).head?=some x by simpa only [List.head?_append_of_ne_nil _ dn] using dx)
  rw [PosaExchange.join_edges da eb, reverse_edges] at old
  have tlast : (D++W).getLast?=some t := (List.getLast?_append_of_ne_nil _ wn).trans wt
  have new := PosaExchange.join_edges tlast eb
  rw [PosaExchange.join_edges da ws,same] at new
  refine ⟨?_,⟨edges A+edges D+edges E,{s(u,x)}+{s(a,b)},{s(a,s)}+{s(t,b)},?_,?_,by simp,by simp⟩,?_,?_,?_⟩
  · simpa only [←List.append_assoc] using
      (((List.reverse_perm A).trans fixed.symm).append_right D).trans List.perm_append_comm |>.append_right E
  · rw [old]; simp only [add_assoc,add_left_comm,add_comm]
  · rw [new]; simp only [add_assoc,add_left_comm,add_comm]
  · simp [List.head?_append,dx]
  · exact PosaExchange.joins (PosaExchange.joins legD legW da ws as') legE tlast eb tb
  · intro z hz
    rw [old,new] at *
    simp only [Multiset.mem_add,Multiset.mem_singleton] at *
    tauto

/-- Detach a whole arm, preserving its order up to reversal, and insert it
into an edge of the other arm. The root-side seam vertex becomes the new
endpoint. Both possible orders of the cut edge are covered. -/
theorem insert_arm {A R : List α} {u p x a b : α}
    (sym : ∀v w,e v w=true → e w v=true) (au : A.head?=some u) (ap : A.getLast?=some p)
    (leg : EdgeChain e (A.reverse++(x::R))) (target : Uses R a b)
    (ua : e u a=true) (pb : e p b=true) :
    ∃Q, (A.reverse++(x::R)).Perm Q ∧ AtMost 2 (A.reverse++(x::R)) Q ∧ Q.head?=some x ∧
      EdgeChain e Q ∧ (∀z∈edges Q,z∈edges (A.reverse++(x::R)) ∨ z=s(u,a) ∨ z=s(p,b)) := by
  have ar := (List.chain'_append.mp leg).1
  have lA : EdgeChain e A := (List.chain'_reverse.mp ar).imp (fun _ _ ed => sym _ _ ed)
  rcases CubicTrap.SwitchGeometry.split_used target with ⟨L,J,rfl⟩|⟨L,J,rfl⟩
  · let D:=x::(L++[a])
    have form : x::(L++a::b::J)=D++(b::J) := by simp [D,List.append_assoc]
    rw [form] at leg ⊢
    have l := List.chain'_append.mp (List.chain'_append.mp leg).2.1
    obtain ⟨perm,cost,hd,lg,edgesQ⟩ := move_arm A A D (b::J) au rfl (show ((x::L)++[a]).getLast?=some a from (List.getLast?_append_of_ne_nil (x::L) (by simp : [a]≠[])).trans rfl) rfl au ap (.refl _) rfl
      lA l.1 l.2.1 (sym _ _ ua) pb
    exact ⟨_,perm,cost,hd,lg,by simpa only [Sym2.eq_swap (a:=a) (b:=u)] using edgesQ⟩
  · let D:=x::(L++[b])
    have form : x::(L++b::a::J)=D++(a::J) := by simp [D,List.append_assoc]
    rw [form] at leg ⊢
    have l := List.chain'_append.mp (List.chain'_append.mp leg).2.1
    obtain ⟨perm,cost,hd,lg,edgesQ⟩ := move_arm A A.reverse D (a::J) au rfl (show ((x::L)++[b]).getLast?=some b from (List.getLast?_append_of_ne_nil (x::L) (by simp : [b]≠[])).trans rfl) rfl
      (by simpa using ap) (by simpa using au) (List.reverse_perm _) (reverse_edges _) ar l.1 l.2.1 (sym _ _ pb) ua
    refine ⟨_,perm,cost,hd,lg,fun z hz => ?_⟩
    simpa only [Sym2.eq_swap (a:=b) (b:=p),or_comm (a:=z=s(p,b)) (b:=z=s(u,a))] using edgesQ z hz

/-- Independent right-arm rotations in the cut graph can be realized
together, without assuming that the exposed arms are isolated. -/
theorem join_rooted_arms (L M R U V : List α) (lu : Rooted e L U) (rv : Rooted e R V) :
    Reach e ((L.reverse++M)++R) ((U.reverse++M)++V) := by
  have left := CubicTrap.PentagonFactor.flip_reach (rooted_prefix (R.reverse++M.reverse) lu).reach
  exact tailReach (by simpa [List.reverse_append,List.append_assoc] using left) (rooted_prefix _ rv).reach

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.insert_arm
