import CycleContact
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
variable {α ι : Type} {e : α → α → Bool}

/-- The first four ports of the mate traversal read starting at the retained far edge. -/
abbrev farArc {m : α→α} (B : Rim e m) := [B.f 3,B.f 4,B.f 0,B.f 1]

/-- An end contacting port zero pivots there and exposes port one. -/
theorem arc_at_zero {m : α→α} (B : Rim e m) (K F : List α) {z : α}
    (fl : F.getLast?=some z) (hit : e z (B.f 0)=true) :
    ∃Q, Rotations e 1 ((K++farArc B)++F) Q ∧ Q.getLast?=some (B.f 1) := by
  let L := K++[B.f 3,B.f 4]
  let Q := L++B.f 0::(B.f 1::F).reverse
  have last := (List.getLast?_append_of_ne_nil (K++farArc B) (by rintro rfl; simp at fl)).trans fl
  have pv : Pivot e ((K++farArc B)++F) z (B.f 0) (B.f 1) Q :=
    ⟨last,hit,L,F,by simp [L,farArc,List.append_assoc],rfl⟩
  exact ⟨Q,.right .start pv.move,pv.last⟩

/-- If the end contacts port four, swap the B4--B0--B1 segment with the
tail starting at B2. The old joins B3--B4 and B1--B2 are replaced by
B3--B2 and z--B4; the resulting end is B1. -/
theorem arc_at_four {m : α→α} (B : Rim e m) (K F : List α) {z : α}
    (fh : F.head?=some (B.f 2)) (fl : F.getLast?=some z)
    (lg : EdgeChain e ((K++farArc B)++F)) (hit : e z (B.f 4)=true) :
    ∃Q, ((K++farArc B)++F).Perm Q ∧ AtMost 2 ((K++farArc B)++F) Q ∧
      EdgeChain e Q ∧ Q.getLast?=some (B.f 1) := by
  let U := K++[B.f 3]
  let M := [B.f 4,B.f 0,B.f 1]
  have eqP : (K++farArc B)++F=(U++M)++F := by simp [U,M,farArc,List.append_assoc]
  obtain ⟨pm,cost,gl,last⟩ := shift_middle (show U.getLast?=some (B.f 3) by simp [U])
    (show M.head?=some (B.f 4) by rfl) (show M.getLast?=some (B.f 1) by rfl)
    fh fl (eqP ▸ lg) ((B.adj 3 _).mpr (.inl rfl)) hit
  exact ⟨_,eqP ▸ pm,eqP ▸ cost,gl,last⟩

theorem arc_tip_repairs (g : Frame α ι e) (B : Rim e g.mate) (K F : List α) {z h : α}
    (hole : g.mate (B.f 1)=h) (fh : F.head?=some (B.f 2)) (fl : F.getLast?=some z)
    (lg : EdgeChain e ((K++farArc B)++F)) (hit : e z (B.f 0)=true ∨ e z (B.f 4)=true) :
    TerminalRepair e ((K++farArc B)++F) h := by
  have touch : e (B.f 1) h=true := (B.adj 1 _).mpr (.inr (.inr hole.symm))
  rcases hit with zero|four
  · obtain ⟨Q,rot,tail⟩ := arc_at_zero B K F fl zero
    exact ⟨Q,Q,rot.reach,.refl _,⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩,
      reach_path g.symm lg rot.reach,B.f 1,.inr tail,touch⟩
  · obtain ⟨Q,pm,cost,legal,tail⟩ := arc_at_four B K F fh fl lg four
    exact ⟨_,Q,.start,pm,cost,legal,B.f 1,.inr tail,touch⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.arc_tip_repairs
