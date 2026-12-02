import LongTailGeometry
import ReciprocalTailThird

namespace CubicTrap.PentagonFactor.CrossedContacts
open Posa PosaExchange Alternating SharpRepair PentEscape ReciprocalTail
open private CubicTrap.PentagonFactor.guarded_chain from ClosedStrandTarget

variable {α ι : Type} {e : α → α → Bool}

/-- An exterior chord attainable by rooted preparation strictly beyond c
either exposes a neighbour of h on the full ordering or permits a live
contact tail of length at most one third of the number of edges minus one.
After preparation at most two more protected turns are used. -/
theorem prepared_one_third [DecidableEq α] (g : Frame α ι e) {A T : List α} {a b c y h f : α}
    (front : A.head? = some a) (back : A.getLast? = some b) (distinct : a ≠ b)
    (root : T.head? = some y) (long : 2 ≤ T.length)
    (nd : (A ++ c::T).Nodup) (leg : EdgeChain e (A ++ c::T))
    (span : ∀ x, x ≠ h → x ∈ A ++ c::T) (safe : ¬Uses (A ++ c::T) f (g.mate f))
    (first : withoutEdge e f (g.mate f) a c = true) (growth : UsableGrowth g f T) :
    let k := withoutEdge e f (g.mate f)
    let P := A ++ c :: T
    ∃ U d, ShieldRoot g f T U ∧ Rooted k P (A ++ c :: U) ∧
      (A ++ c :: U).getLast? = some d ∧
      (k d h = true ∨ ∃ Q n, AtMostTwo k c (A ++ c :: U) Q ∧
        LiveTail k c Q n ∧ n ≤ (P.length - 2) / 3 ∧ n ≤ T.length) := by
  let k := withoutEdge e f (g.mate f)
  obtain ⟨U,d,arm,full,tip,exit⟩ := rotated_return_of_usable g front back distinct root long
    nd leg span first growth
  have un : U ≠ [] := by rintro rfl; simp at tip
  have fullTip : (A ++ c::U).getLast? = some d := by
    rw [show A ++ c::U = (A ++ [c]) ++ U by simp, List.getLast?_append_of_ne_nil _ un, tip]
  refine ⟨U,d,arm,full,fullTip,?_⟩
  rcases exit with exposed | ⟨x,mem,ret⟩
  · exact Or.inl exposed
  right
  have len := (reach_perm arm.deleted.reach).length_eq
  have size : 2 ≤ A.length := by
    cases A with
    | nil => simp at front
    | cons a' A =>
      cases A with
      | nil => simp_all
      | cons a'' A => simp
  have allLeg : EdgeChain k (A ++ c::T) :=
    CubicTrap.PentagonFactor.guarded_chain f (g.mate f) leg safe
  have bc : k b c = true :=
    (List.chain'_append.mp allLeg).2.2 b (by simp [back]) c (by simp)
  obtain ⟨L,R,rfl⟩ := List.append_of_mem mem
  have hb : (R.reverse ++ x::L.reverse).head? = some b := by
    simpa [List.reverse_append,List.append_assoc] using
      (show (L ++ x::R).reverse.head? = some b by rw [List.head?_reverse]; exact back)
  obtain ⟨Q,n,moves,live,bound,short,_⟩ := one_third L R U x c front hb tip first bc ret size
  refine ⟨Q,n,?_,live,?_,?_⟩
  · simpa [List.append_assoc] using moves
  · simp only [List.length_append,List.length_cons]
    omega
  · omega

end CubicTrap.PentagonFactor.CrossedContacts

#print axioms CubicTrap.PentagonFactor.CrossedContacts.prepared_one_third
