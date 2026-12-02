import SwitchSimulation
import PentSaturation

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private forced_two impossible_end from PentSaturation
open private CubicTrap.SwitchGeometry.pivot_used from SwitchSimulation
variable {α ι : Type} {e : α → α → Bool}

private theorem gap_end_mem {p : List α} {v : α} (tip : IsEnd p v) : v∈p := by
  rcases tip with h|h
  · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
    exact .head _
  · exact List.mem_of_getLast? h

private theorem gap_sides (g : Frame α ι e) (A : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true))
    (present : ∀ t : Fin 5,t≠1 → A.f t∈P) (absent : A.f 1∉P)
    (away0 : ¬IsEnd P (A.f 0)) (away2 : ¬IsEnd P (A.f 2)) :
    (Uses P (A.f 0) (A.f 4) ∧ Uses P (A.f 0) (g.mate (A.f 0))) ∧
    (Uses P (A.f 2) (A.f 3) ∧ Uses P (A.f 2) (g.mate (A.f 2))) := by
  constructor
  · apply forced_two nd (present 0 (by decide)) away0
    intro x used
    rcases (A.adj 0 _).mp (uses_legal g.symm leg used) with h|h|h
    · exact .inl h
    · exact (absent (h ▸ uses_mem_right used)).elim
    · exact .inr h
  · apply forced_two nd (present 2 (by decide)) away2
    intro x used
    rcases (A.adj 2 _).mp (uses_legal g.symm leg used) with h|h|h
    · exact (absent (h ▸ uses_mem_right used)).elim
    · exact .inl h
    · exact .inr h

/-- Once 0, 2 and 4 are excluded as possible tips, the punctured rim at
1 is the full path 0--4--3--2 with external matching only at 0 and 2. -/
theorem gap_normal (g : Frame α ι e) (A : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true))
    (present : ∀t : Fin 5,t≠1 → A.f t∈P) (absent : A.f 1∉P)
    (away0 : ¬IsEnd P (A.f 0)) (away2 : ¬IsEnd P (A.f 2))
    (off : ¬Uses P (A.f 4) (g.mate (A.f 4))) (away4 : ¬IsEnd P (A.f 4)) :
    (∀ t, ¬IsEnd P (A.f t)) ∧
    (∀t : Fin 5,Uses P (A.f t) (A.f (t+1)) ↔ t=2 ∨ t=3 ∨ t=4) ∧
    (∀t : Fin 5,Uses P (A.f t) (g.mate (A.f t)) ↔ t=0 ∨ t=2) := by
  obtain ⟨a,b⟩ := gap_sides g A nd leg present absent away0 away2
  have four : Uses P (A.f 4) (A.f 3) ∧ Uses P (A.f 4) (A.f 0) := by
    apply forced_two nd (present 4 (by decide)) away4
    intro x used
    rcases (A.adj 4 _).mp (uses_legal g.symm leg used) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (off (h ▸ used)).elim
  have sep : A.f 2≠A.f 4 := fun h => (by decide : (2:Fin 5)≠4) (A.f.injective h)
  have no3 := impossible_end nd sep (uses_symm b.1) (uses_symm four.1)
  have n3 : ¬Uses P (A.f 3) (g.mate (A.f 3)) := fun u =>
    (neighbors_of_two nd sep (uses_symm b.1) (uses_symm four.1) u).elim (A.external 3 2) (A.external 3 4)
  have n1 : ¬IsEnd P (A.f 1) := fun tip => absent (gap_end_mem tip)
  have n01 : ¬Uses P (A.f 0) (A.f 1) := fun u => absent (uses_mem_right u)
  have n12 : ¬Uses P (A.f 1) (A.f 2) := fun u => absent (uses_mem u)
  have nm1 : ¬Uses P (A.f 1) (g.mate (A.f 1)) := fun u => absent (uses_mem u)
  have u34 := uses_symm four.1
  refine ⟨?_,?_,?_⟩ <;> intro t <;> fin_cases t <;> simp_all

private theorem gap_pivot {p : List α} {z x : α}
    (tip : IsEnd p z) (mem : x ∈ p) (sep : x≠z) (adj : e z x=true) :
    ∃ q y, Rotations e 1 p q ∧ IsEnd q y ∧ Uses p x y ∧
      edges p+{s(x,z)}=edges q+{s(x,y)} := by
  rcases tip with h|h
  · obtain ⟨y,q,piv⟩ := pivot_at (p:=p.reverse) (by simpa using h)
      (List.mem_reverse.mpr mem) sep adj
    exact ⟨q.reverse,y,.left .start piv.move,.inl (by simpa using piv.last),
      by simpa only [Uses,reverse_edges] using CubicTrap.SwitchGeometry.pivot_used piv,
      by simpa only [reverse_edges] using piv.balance⟩
  · obtain ⟨y,q,piv⟩ := pivot_at h mem sep adj
    exact ⟨q,y,.right .start piv.move,.inr piv.last,CubicTrap.SwitchGeometry.pivot_used piv,piv.balance⟩

/-- Rotating the tip at port 4 about port 3 exposes port 2 or deletes
the matching edge at 3 and expels every tip from the punctured pentagon.
No matching edge is added in either case. -/
theorem gap_tip_turn (g : Frame α ι e) (A : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (leg : P.Chain' (fun x y => e x y=true))
    (present : ∀t : Fin 5,t≠1 → A.f t∈P) (absent : A.f 1∉P)
    (away0 : ¬IsEnd P (A.f 0)) (away2 : ¬IsEnd P (A.f 2))
    (tip : IsEnd P (A.f 4)) :
    ∃ Q y, Rotations e 1 P Q ∧ IsEnd Q y ∧
      edges P+{s(A.f 3,A.f 4)}=edges Q+{s(A.f 3,y)} ∧
      (∀v,Uses Q v (g.mate v) → Uses P v (g.mate v)) ∧
      (y=A.f 2 ∨ (y=g.mate (A.f 3) ∧ ∀t,¬IsEnd Q (A.f t))) := by
  classical
  obtain ⟨a,b⟩ := gap_sides g A nd leg present absent away0 away2
  have d {i j : Fin 5} (ne : i≠j) : A.f i≠A.f j := fun eqv => ne (A.f.injective eqv)
  obtain ⟨Q,y,rot,tipy,cut,bal⟩ := gap_pivot tip (present 3 (by decide))
    (d (by decide : (3:Fin 5)≠4)) ((A.adj 4 _).mpr (.inl rfl))
  have carry : ∀v,Uses Q v (g.mate v) → Uses P v (g.mate v) := by
    intro v use
    have h : s(v,g.mate v)∈edges Q+{s(A.f 3,y)} := Multiset.mem_add.mpr (.inl use)
    rw [←bal] at h
    rcases Multiset.mem_add.mp h with old|added
    · exact old
    · rcases Sym2.eq_iff.mp (Multiset.mem_singleton.mp added) with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact (A.external 3 4 h).elim
      · exact (A.external 4 3 h).elim
  refine ⟨Q,y,rot,tipy,bal,carry,?_⟩
  rcases (A.adj 3 y).mp (uses_legal g.symm leg cut) with t|t|t
  · exact .inl t
  · exact (impossible_end nd (d (by decide : (3:Fin 5)≠0)) (uses_symm (t ▸ cut)) (uses_symm a.1) tip).elim
  · refine .inr ⟨t,?_⟩
    subst y
    have rimdiff (i j : Fin 5) : s(A.f i,A.f j)≠s(A.f 3,g.mate (A.f 3)) := by
      intro eqv
      rcases Sym2.eq_iff.mp eqv with ⟨_,bad⟩|⟨bad,_⟩
      · exact A.external 3 j bad.symm
      · exact A.external 3 i bad.symm
    have kept {u v} (edge : Uses P u v) (diff : s(u,v)≠s(A.f 3,g.mate (A.f 3))) : Uses Q u v := by
      have h : s(u,v)∈edges P+{s(A.f 3,A.f 4)} := Multiset.mem_add.mpr (.inl edge)
      rw [bal] at h
      exact (Multiset.mem_add.mp h).resolve_right (fun hs => diff (Multiset.mem_singleton.mp hs))
    have keepExt (i : Fin 5) (ne : i≠3) (edge : Uses P (A.f i) (g.mate (A.f i))) :
        Uses Q (A.f i) (g.mate (A.f i)) := by
      apply kept edge
      intro eqv
      rcases Sym2.eq_iff.mp eqv with ⟨bad,_⟩|⟨bad,_⟩
      · exact d ne bad
      · exact A.external 3 i bad.symm
    have added : Uses Q (A.f 3) (A.f 4) := by
      have h : s(A.f 3,A.f 4)∈edges P+{s(A.f 3,A.f 4)} := Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
      rw [bal] at h
      exact (Multiset.mem_add.mp h).resolve_right (fun hs => rimdiff 3 4 (Multiset.mem_singleton.mp hs))
    have u04 := kept a.1 (rimdiff 0 4)
    have u23 := kept b.1 (rimdiff 2 3)
    have perm := reach_perm rot.reach
    have ndq := perm.nodup_iff.mpr nd
    intro i
    fin_cases i
    · exact impossible_end ndq (A.external 0 4) (keepExt 0 (by decide) a.2) u04
    · exact fun t => absent (perm.mem_iff.mp (gap_end_mem t))
    · exact impossible_end ndq (A.external 2 3) (keepExt 2 (by decide) b.2) u23
    · exact impossible_end ndq (d (by decide : (2:Fin 5)≠4)) (uses_symm u23) added
    · exact impossible_end ndq (d (by decide : (0:Fin 5)≠3)) (uses_symm u04) (uses_symm added)

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.gap_normal
#print axioms CubicTrap.PentagonFactor.gap_tip_turn
