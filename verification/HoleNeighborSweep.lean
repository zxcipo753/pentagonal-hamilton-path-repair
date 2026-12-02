import NormalArm
import RootGirthDensity
import RootTargetShield

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.UpToReverse.perm from ArmDescent
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

private theorem see_up_to_reverse {P Q : List α} {z h : α} (r : UpToReverse e P Q)
    (endz : IsEnd Q z) (hit : e z h=true) : RotationExposure e P h := by
  rcases r with left|right
  · exact ⟨_,z,left,endz,hit⟩
  · exact ⟨_,z,right,by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using endz,hit⟩

/-- The moving tip of the right arm sees the opposite path-neighbour u.
Cutting ux makes the prescribed neighbour x of the hole the new tip. -/
private theorem pivot_to_target (K S : List α) {u z x : α}
    (ku : K.getLast?=some u) (sz : S.getLast?=some z) (hit : e z u=true) :
    ∃ Q, Q∈rightMoves e (K++[x]++S) ∧ Q.getLast?=some x := by
  obtain ⟨J,rfl⟩ := List.getLast?_eq_some_iff.mp ku
  let T := J++u::(x::S).reverse
  have tail : ((J++[u]++[x])++S).getLast?=some z :=
    (List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at sz)).trans sz
  have pv : Pivot e ((J++[u]++[x])++S) z u x T :=
    ⟨tail,hit,J,S,by simp [List.append_assoc],rfl⟩
  exact ⟨T,pv.move,pv.last⟩

/-- A failed tip search past the two path-neighbours of x leaves a
nongrowing arm. Its support is the old right side together with a prefix
of the left side. Its root v, the middle vertex x, and the attachment u
remain in the same order throughout the segment transfers (up to reversal). -/
def SideObstruction (e : α → α → Bool) (L R : List α) (u x v : α) : Prop :=
  ∃ A K S : List α, L=A++K ∧ K.getLast?=some u ∧ S.head?=some v ∧
    (∀w, w∈S ↔ w∈A ∨ w∈R) ∧ R.length≤S.length ∧
    UpToReverse e (L++[x]++R) (K++[x]++S) ∧ ¬CanGrowRight e S

theorem sweep_hole_neighbour (L R : List α) {u x v h : α}
    (lu : L.getLast?=some u) (rv : R.head?=some v) (long : 2≤R.length)
    (nd : (L++[x]++R).Nodup) (sup : ∀z,z∈L++[x]++R ↔ z≠h)
    (deg : ∀z,e z x=true → z=u ∨ z=v ∨ z=h) (near : e x h=true) :
    RotationExposure e (L++[x]++R) h ∨ SideObstruction e L R u x v := by
  obtain ⟨K,S,suf,ku,sv,inc,le,run,out⟩ := buffer_descent e L [x] R lu rv nd sup
  have pm := run.perm
  have clean := pm.nodup_iff.mpr nd
  have cut := (List.nodup_append.mp clean).2.2
  rcases out with trapped|⟨z,last,edge⟩
  · right
    obtain ⟨A,split⟩ := suf
    refine ⟨A,K,S,split.symm,ku,sv,?_,le,run,trapped⟩
    subst L
    have small := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.2
    have off := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
    intro w
    constructor
    · intro inside
      have all := pm.mem_iff.mp (List.mem_append_right _ inside)
      simp only [List.mem_append,List.mem_singleton] at all
      rcases all with ((ha|hk)|rfl)|hr
      · exact .inl ha
      · exact (cut (List.mem_append_left _ hk) inside).elim
      · exact (cut (List.mem_append_right _ (by simp)) inside).elim
      · exact .inr hr
    · rintro (ha|hr)
      · have all := pm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha)))
        rcases List.mem_append.mp all with mid|ans
        · rcases List.mem_append.mp mid with hk|hx
          · exact (small ha hk).elim
          · exact (off (List.mem_append_left _ ha) hx).elim
        · exact ans
      · exact inc w hr
  · left
    have zz := List.mem_of_getLast? last
    have endz : IsEnd (K++[x]++S) z :=
      .inr ((List.getLast?_append_of_ne_nil _ (by rintro rfl; simp at last)).trans last)
    have zu : z≠u := fun eqv => cut (List.mem_append_left _ (List.mem_of_getLast? ku)) (eqv ▸ zz)
    have zv := (CubicTrap.PentagonFactor.ends_separate (List.nodup_append.mp clean).2.1
      (long.trans le) sv last).symm
    have zh := (sup z).mp (pm.mem_iff.mp (List.mem_append_right _ zz))
    rcases edge with hit|hit|⟨y,mem,hit⟩
    · exact see_up_to_reverse run endz hit
    · obtain ⟨T,mv,tl⟩ := pivot_to_target (x:=x) K S ku last hit
      exact see_up_to_reverse (run.follow (.right .start mv)) (.inr tl) near
    · obtain rfl := List.mem_singleton.mp mem
      exact ((deg z hit).elim zu (fun h => h.elim zv zh)).elim

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.sweep_hole_neighbour
