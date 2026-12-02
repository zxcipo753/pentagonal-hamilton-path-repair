import AdverseExchange
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape RootMoves
open private CubicTrap.HaarPentagon.follow_arc from ArcTurn
open private CubicTrap.PentagonFactor.used_oriented from PentSaturation
open private PosaExchange.join_edges from DoubleShortcut
variable {α ι : Type} {e : α → α → Bool}

private theorem suffix_rim_edge (g : Frame α ι e) (B : Rim e g.mate) {P U S : List α} {i j : Fin 5}
    (nd : P.Nodup) (shape : P=U++S) (last : U.getLast?=some (g.mate (B.f 3)))
    (first : S.head?=some (B.f 3)) (atI : B.f i∈S) (edge : Uses P (B.f i) (B.f j)) :
    Uses S (B.f i) (B.f j) := by
  subst P
  change s(B.f i,B.f j)∈edges (U++S) at edge
  rw [PosaExchange.join_edges last first] at edge
  rcases Multiset.mem_add.mp edge with early|late
  · rcases Multiset.mem_add.mp early with u|cut
    · exact ((List.nodup_append.mp nd).2.2 (uses_mem (show Uses U (B.f i) (B.f j) from u)) atI).elim
    · rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp cut) with eqv|eqv
      · exact (B.external 3 i eqv.1.symm).elim
      · exact (B.external 3 j eqv.2.symm).elim
  · exact late

/-- In the adverse orientation, the explicit cut and the five-port
traversal follow from the two through-block edge traces. -/
theorem adverse_cut (g : Frame α ι e) (B : Rim e g.mate) {P : List α} {z : α}
    (nd : P.Nodup) (start : P.head?=some z) (form : ThroughMate g B P)
    (orientation : ∃ l t, P=l++g.mate (B.f 3)::B.f 3::t) :
    ∃ C F : List α, P=(C.reverse++farArc B)++F ∧
      C.head?=some (g.mate (B.f 3)) ∧ C.getLast?=some z ∧
      F.head?=some (B.f 2) ∧ 2≤F.length := by
  obtain ⟨L,T,dir⟩ := orientation
  let U := L++[g.mate (B.f 3)]
  let S := B.f 3::T
  have full : P=U++S := by simpa [U,S,List.append_assoc] using dir
  have last : U.getLast?=some (g.mate (B.f 3)) := by simp [U]
  have head : S.head?=some (B.f 3) := rfl
  have toS {i j} := @suffix_rim_edge α ι e g B P U S i j nd full last head
  have e34 := toS (i:=3) (j:=4) (.head _) ((form.2.1 3).mpr (by decide))
  have e40 := toS (i:=4) (j:=0) (uses_mem_right e34) ((form.2.1 4).mpr (by decide))
  have e01 := toS (i:=0) (j:=1) (uses_mem_right e40) ((form.2.1 0).mpr (by decide))
  have e12 := toS (i:=1) (j:=2) (uses_mem_right e01) ((form.2.1 1).mpr (by decide))
  have distinct : [B.f 3,B.f 4,B.f 0,B.f 1,B.f 2].Nodup :=
    List.Nodup.map B.f.injective (by decide : ([3,4,0,1,2]:List (Fin 5)).Nodup)
  obtain ⟨R,arc⟩ := CubicTrap.HaarPentagon.follow_arc
    (List.nodup_append.mp (full ▸ nd)).2.1 head distinct e34 e40 e01 e12
  have total : P=(U++farArc B)++B.f 2::R := by simp [full,arc,farArc,List.append_assoc]
  have uh : U.head?=some z := by
    have ne : U≠[] := by simp [U]
    rw [full,List.head?_append_of_ne_nil U ne] at start
    exact start
  refine ⟨U.reverse,B.f 2::R,by simpa only [List.reverse_reverse] using total,
    by simpa using last,by simpa using uh,rfl,?_⟩
  cases R with
  | nil => exact (form.1 2 (.inr (by simp [total]))).elim
  | cons x t => simp

/-- Every normal mate traversal has these two flanks, in one of the
two orientations of the original ordering. -/
theorem normal_split (g : Frame α ι e) (B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (normal : ThroughMate g B P) :
    ∃ O K F : List α, (O=P ∨ O=P.reverse) ∧ O=(K++farArc B)++F ∧
      K.getLast?=some (g.mate (B.f 3)) ∧ F.head?=some (B.f 2) ∧ 2≤F.length := by
  have used := (normal.2.2 3).mpr (by decide)
  have build {O} (dir : O=P ∨ O=P.reverse) (on : O.Nodup) (nf : ThroughMate g B O)
      (walk : ∃ l t,O=l++g.mate (B.f 3)::B.f 3::t) :
      ∃ O K F : List α, (O=P ∨ O=P.reverse) ∧ O=(K++farArc B)++F ∧
        K.getLast?=some (g.mate (B.f 3)) ∧ F.head?=some (B.f 2) ∧ 2≤F.length := by
    have ne : O≠[] := by
      rintro rfl
      obtain ⟨l,t,eqv⟩ := walk
      simp at eqv
    obtain ⟨z,start⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
    obtain ⟨C,F,shape,head,_,fh,sz⟩ := adverse_cut g B on start nf walk
    exact ⟨O,C.reverse,F,dir,shape,by simpa using head,fh,sz⟩
  rcases CubicTrap.PentagonFactor.used_oriented used with ⟨l,t,sp⟩|rev
  · have rf : ThroughMate g B P.reverse := by
      refine ⟨fun i tip => normal.1 i (by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using tip),?_,?_⟩
      · intro i; simpa only [Uses,reverse_edges] using normal.2.1 i
      · intro i; simpa only [Uses,reverse_edges] using normal.2.2 i
    apply build (Or.inr rfl) (List.nodup_reverse.mpr nd) rf
    refine ⟨t.reverse,l.reverse,?_⟩
    simp [sp,List.reverse_append,List.append_assoc]
  · exact build (.inl rfl) nd normal rev

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.adverse_cut

#print axioms CubicTrap.PentagonFactor.normal_split
