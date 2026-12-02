import ArcContacts
import FinalShield
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair RootMoves PentEscape
open private CubicTrap.PentagonFactor.ends_separate from PentSaturation
variable {α ι : Type} {e : α→α→Bool}

theorem arc_end_at_mate (g : Frame α ι e) (B : Rim e g.mate) (K F : List α) {z h}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3)))
    (fh : F.head?=some (B.f 2)) (fl : F.getLast?=some z)
    (legal : EdgeChain e ((K++farArc B)++F)) (hit : e z (g.mate (B.f 3))=true) :
    TerminalRepair e ((K++farArc B)++F) h := by
  obtain ⟨J,rfl⟩ := List.getLast?_eq_some_iff.mp kl
  obtain ⟨T,eqF⟩ := List.head?_eq_some_iff.mp fh
  let d := g.mate (B.f 3)
  let tail := B.f 4::B.f 0::B.f 1::F
  let Q := J++d::(B.f 3::tail).reverse
  have last := (List.getLast?_append_of_ne_nil (((J++[d])++farArc B)) (by rintro rfl; simp at fl)).trans fl
  have first : Pivot e (((J++[d])++farArc B)++F) z d (B.f 3) Q :=
    ⟨last,hit,J,tail,by simp [tail,farArc,List.append_assoc],rfl⟩
  let G := J++[d]++T.reverse
  let S := G++B.f 2::[B.f 3,B.f 4,B.f 0,B.f 1]
  have eqQ : Q=G++B.f 2::B.f 1::[B.f 0,B.f 4,B.f 3] := by
    simp [Q,G,tail,eqF,List.reverse_cons,List.append_assoc]
  have next : Pivot e Q (B.f 3) (B.f 2) (B.f 1) S :=
    ⟨first.last,(B.adj 3 _).mpr (.inl rfl),G,[B.f 0,B.f 4,B.f 3],eqQ,rfl⟩
  have run : Rotations e 2 (((J++[d])++farArc B)++F) S := (.right (.right .start first.move) next.move)
  exact ⟨S,S,run.reach,.refl _,⟨edges S,0,0,by simp,by simp,by simp,by simp⟩,
    reach_path g.symm legal run.reach,B.f 1,.inr next.last,(B.adj 1 _).mpr (.inr (.inr hole.symm))⟩

/-- At a reachable end of the arm rooted at port 2, any contact with the
four removed ports, the hole, or the opposite attachment is a repair. -/
theorem arc_boundary_repair (g : Frame α ι e) (B : Rim e g.mate) (K F : List α) {z h}
    (hole : g.mate (B.f 1)=h) (kl : K.getLast?=some (g.mate (B.f 3)))
    (fh : F.head?=some (B.f 2)) (fl : F.getLast?=some z) (len : 2≤F.length)
    (nd : ((K++farArc B)++F).Nodup) (legal : EdgeChain e ((K++farArc B)++F))
    (noHole : h∉F)
    (hit : e z h=true ∨ e z (g.mate (B.f 3))=true ∨ ∃v∈farArc B, e z v=true) :
    TerminalRepair e ((K++farArc B)++F) h := by
  have final := (List.getLast?_append_of_ne_nil (K++farArc B) (by rintro rfl; simp at fl)).trans fl
  have mateHit := arc_end_at_mate g B K F hole kl fh fl legal
  rcases hit with easy|touch|⟨v,mem,edge⟩
  · exact TerminalRepair.exposed legal (.inr final) easy
  · exact mateHit touch
  have zm := List.mem_of_getLast? fl
  have ndf := (List.nodup_append.mp nd).2.1
  have notTwo := CubicTrap.PentagonFactor.ends_separate ndf len fh fl
  have outside (i : Fin 5) : z≠B.f i := by
    by_cases two : i=2
    · exact two ▸ notTwo.symm
    · have mi : B.f i∈farArc B := by
        have tab : i=3 ∨ i=4 ∨ i=0 ∨ i=1 := by omega
        rcases tab with h|h|h|h <;> subst i <;> simp [farArc]
      intro eqv
      exact (List.nodup_append.mp nd).2.2 (List.mem_append_right K mi) (eqv ▸ zm)
  have matchOnly (i : Fin 5) (hi : e z (B.f i)=true) : z=g.mate (B.f i) := by
    rcases (B.adj i z).mp (g.symm _ _ hi) with h|h|h
    · exact (outside _ h).elim
    · exact (outside _ h).elim
    · exact h
  simp only [farArc,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · have bad := matchOnly 3 edge
    have dm := List.mem_of_getLast? kl
    exact ((List.nodup_append.mp nd).2.2 (List.mem_append_left _ dm) (bad ▸ zm)).elim
  · exact arc_tip_repairs g B K F hole fh fl legal (.inr edge)
  · exact arc_tip_repairs g B K F hole fh fl legal (.inl edge)
  · exact (noHole ((matchOnly 1 edge).trans hole ▸ zm)).elim

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.arc_boundary_repair
