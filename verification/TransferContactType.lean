import TransferPivotBound
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape RootMoves
open private CubicTrap.PentagonFactor.inserted_tip from TransferPivotBound
open private CubicTrap.PentagonFactor.recut from CrossingInsertion
open private CubicTrap.PentagonFactor.forced_two from PentSaturation
open private CubicTrap.PentagonFactor.SaturatedRouting.center from FourGateTargets
variable {α ι : Type} {e : α → α → Bool}

private theorem rim_port_contacts {i j l : Fin 5} (far : i=2 ∨ i=3)
    (step : j=i-1 ∨ j=i+1) (opp : l=j-1 ∨ l=j+1) : l=i ∨ l=0 ∨ l=1 ∨ l=4 := by
  exact (show ∀i j l : Fin 5, (i=2 ∨ i=3) → (j=i-1 ∨ j=i+1) →
      (l=j-1 ∨ l=j+1) → l=i ∨ l=0 ∨ l=1 ∨ l=4 by decide) i j l far step opp

/-- At a feasible transfer with an internal root partner, exactly one of
the two consecutive edges y-q and q-z is a matching edge. For an in-block
pivot the entire recipient contact is determined in advance. -/
theorem transfer_chord_type (g : Frame α ι e) (A B V : List α) {x u q y z : α}
    (head : A.head?=some u) (tip : A.getLast?=some y)
    (loc : g.block y=g.block (g.mate u)) (own : g.mate u∈q::B)
    (interior : (A++q::B).getLast?≠some (g.mate u)) (last : V.getLast?=some z)
    (other : V.head?≠some (g.mate u)) (contact : e z q=true)
    (nd : ((A++q::B).reverse++(x::V)).Nodup) (lg : EdgeChain e ((A++q::B).reverse++(x::V))) :
    (q=g.mate y ∧ z≠g.mate q) ∨ (q≠g.mate y ∧ z=g.mate q) := by
  let C:=frameRim g (g.mate u)
  have centre : C.f 0=g.mate u := CubicTrap.PentagonFactor.SaturatedRouting.center g _
  have wt : (q::B).getLast?≠some (g.mate u) := by
    simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using interior
  have run:=Reach.right Reach.start (CubicTrap.PentagonFactor.recut A B V (x:=x) last contact)
  have na:=List.nodup_reverse.mp ((reach_perm run).nodup_iff.mpr nd)
  have lb:=(List.chain'_reverse.mp (reach_path g.symm lg run)).imp (fun _ _ ed => g.symm _ _ ed)
  have vn : V≠[] := by rintro rfl; simp at last
  have far : y=C.f 2 ∨ y=C.f 3 := CubicTrap.PentagonFactor.inserted_tip g head tip loc
    (List.mem_append_right V own) (by rwa [List.head?_append_of_ne_nil _ vn])
    (by simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using wt) na lb
  obtain ⟨i,yi,fi⟩ : ∃i : Fin 5, y=C.f i ∧ (i=2 ∨ i=3) :=
    far.elim (fun h => ⟨2,h,.inl rfl⟩) (fun h => ⟨3,h,.inr rfl⟩)
  have clean := List.nodup_append.mp nd
  have und := List.nodup_reverse.mp clean.1
  have ule := (List.chain'_reverse.mp (List.chain'_append.mp lg).1).imp (fun _ _ ed => g.symm _ _ ed)
  have split := List.nodup_append.mp und
  have nz {p} (mem : p∈A++q::B) : z≠p := by
    rintro rfl
    exact clean.2.2 (List.mem_reverse.mpr mem) (.tail x (List.mem_of_getLast? last))
  have ymem := List.mem_of_getLast? tip
  have zny := nz (List.mem_append_left (q::B) ymem)
  have touch : e y q=true := (List.chain'_append.mp ule).2.2 y (by simp [tip]) q (by simp)
  have alternatives : (∃j : Fin 5, (j=i-1 ∨ j=i+1) ∧ q=C.f j) ∨ q=g.mate y := by
    rcases (C.adj i q).mp (yi ▸ touch) with h|h|h
    · exact .inl ⟨i-1,.inl rfl,h⟩
    · exact .inl ⟨i+1,.inr rfl,h⟩
    · exact .inr (yi ▸ h)
  rcases alternatives with ⟨j,step,qj⟩|mq
  swap
  · exact .inl ⟨mq,by rw [mq,g.invol]; exact zny⟩
  · right
    have jn : j≠0 := (show ∀i j : Fin 5,(i=2 ∨ i=3) → (j=i-1 ∨ j=i+1) → j≠0 by decide) i j fi step
    have neq : q≠g.mate u := fun h => jn (C.f.injective (qj.symm.trans (h.trans centre.symm)))
    have ab := (List.chain'_append.mp ule).2.1
    have um := List.mem_of_mem_head? (show u∈A.head? by simp [head])
    have sides : Uses (q::B) (g.mate u) (C.f 4) ∧ Uses (q::B) (g.mate u) (C.f 1) := by
      apply CubicTrap.PentagonFactor.forced_two split.2.1 own
        (fun edge => edge.elim (by simpa only [List.head?_cons,Option.some.injEq] using neq) wt)
      intro v uv
      have adj := uses_legal g.symm ab uv
      rw [←centre] at adj
      rcases (C.adj 0 _).mp adj with d|d|d
      · exact .inl d
      · exact .inr d
      · rw [centre,g.invol] at d
        exact (split.2.2 um (d ▸ uses_mem_right uv)).elim
    have elimrim (l : Fin 5) (lr : l=j-1 ∨ l=j+1) : z≠C.f l := by
      rcases rim_port_contacts fi step lr with h|h|h|h
      · simpa only [h,←yi] using zny
      · exact nz (List.mem_append_right A (by simpa only [h,centre] using own))
      · exact nz (List.mem_append_right A (by simpa only [h] using uses_mem_right sides.2))
      · exact nz (List.mem_append_right A (by simpa only [h] using uses_mem_right sides.1))
    refine ⟨fun h => C.external i j ((congrArg g.mate yi).symm.trans (h.symm.trans qj)),?_⟩
    rcases (C.adj j z).mp (qj ▸ g.symm _ _ contact) with near|near|matchEdge
    · exact (elimrim _ (.inl rfl) near).elim
    · exact (elimrim _ (.inr rfl) near).elim
    · simpa only [qj] using matchEdge
end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.transfer_chord_type
