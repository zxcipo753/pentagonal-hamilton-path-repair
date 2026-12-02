import PuncturedFull
namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape
open private CubicTrap.Alternating.pivot_balance_right from FrontGain
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private CubicTrap.PentEscape.can_turn CubicTrap.PentEscape.Next from PentEscape
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
open private CubicTrap.PentagonFactor.forced_two CubicTrap.PentagonFactor.impossible_end
  CubicTrap.PentagonFactor.prior_edge CubicTrap.PentagonFactor.used_oriented from PentSaturation
variable {α ι : Type} {e : α → α → Bool}

/-- With the initial vertex fixed, a trapped orbit avoiding its root block
reaches an ordering using all five external edges of its moving-end block. -/
theorem rooted_saturated_block (g : Frame α ι e) {A : List α} {r : α} (ar : A.head?=some r)
    (nd : A.Nodup) (leg : A.Chain' (fun x y => e x y=true)) (stuck : ¬CanGrowRight e A)
    (apart : ∀ b∈g.tipBlocks A,b≠g.block r) :
    ∃q z, Rooted e A q ∧ q.getLast?=some z ∧
      (∀q', Rooted e A q' → matchCount g.mate q'≤matchCount g.mate q) ∧
      ∀i, Uses q ((frameRim g z).f i) (g.mate ((frameRim g z).f i)) := by
  classical
  let states := A.permutations.toFinset.filter (Rooted e A)
  have belongs (T : List α) : T∈states ↔ Rooted e A T := by
    simp only [states,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
    exact ⟨And.right,fun h => ⟨reach_perm h.reach,h⟩⟩
  obtain ⟨q,among,maximum⟩ := states.exists_max_image (matchCount g.mate) ⟨A,(belongs A).mpr .refl⟩
  have run := (belongs q).mp among
  have maximal (T) (p : Rooted e A T) := maximum T ((belongs T).mpr p)
  have perm := reach_perm run.reach
  have qnd := perm.nodup_iff.mpr nd
  have qleg := reach_path g.symm leg run.reach
  obtain ⟨z,zt⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (show q≠[] by
    rintro rfl; have x := run.head.trans ar; contradiction))
  have covers {T x z} (rt : Rooted e A T) (tip : T.getLast?=some z) (edge : e z x=true) : x∈T := by
    by_contra no
    exact stuck ⟨T,z,x,rt,tip,fun mem => no ((reach_perm rt.reach).mem_iff.mpr mem),edge⟩
  have matched {T z} (rt : Rooted e A T) (tip : T.getLast?=some z)
      (score : matchCount g.mate T=matchCount g.mate q) : Uses T z (g.mate z) := by
    by_contra unused
    have ed := (g.adj z (g.mate z)).mpr (.inl rfl)
    have ne : g.mate z≠z := fun eqv => g.outside z (congrArg g.block eqv)
    obtain ⟨u,y,m,uy,bal⟩ := CubicTrap.Alternating.pivot_balance_right tip (covers rt tip ed) ne ed
    have gain := matchCount_gain g.mate g.invol bal (g.invol z) (by
      rw [g.invol z]; rintro rfl; exact unused (uses_symm uy))
    have bound := maximal u (rt.tail m)
    omega
  let B := frameRim g z
  have zero : B.f 0=z := by simp [B,frameRim,CubicTrap.PentEscape.listing]
  have last : q.getLast?=some (B.f 0) := zero ▸ zt
  have use0 := matched run last rfl
  have d {i j : Fin 5} (diff : i≠j) : B.f i≠B.f j := fun h => diff (B.f.injective h)
  have row (i : Fin 5) : g.block (B.f i)=g.block z := (CubicTrap.PentagonFactor.rim_blocks g B i).trans (congrArg g.block zero)
  have acc : g.block z∈g.tipBlocks A := ⟨q,z,run,zt,rfl⟩
  have inner {i : Fin 5} (ne : i≠0) : ¬IsEnd q (B.f i) := by
    rintro (hr|ht)
    · exact apart _ acc ((row i).symm.trans (congrArg g.block (Option.some.inj (hr.symm.trans (run.head.trans ar)))))
    · exact ne (B.f.injective (Option.some.inj (ht.symm.trans last)))
  have nozero (i : Fin 5) (u : Uses q (B.f i) (B.f 0)) :=
    CubicTrap.PentagonFactor.impossible_end qnd (B.external 0 i) use0 (uses_symm u) (.inr last)
  have n1 : e (B.f 0) (B.f 1)=true := (B.adj ..).mpr (.inr (.inl rfl))
  have n4 : e (B.f 0) (B.f 4)=true := (B.adj ..).mpr (.inl rfl)
  obtain ⟨a12,m1⟩ := CubicTrap.PentagonFactor.forced_two (a:=B.f 2) (b:=g.mate (B.f 1)) qnd
    (covers run last n1) (inner (by decide)) (by
      intro c u
      rcases (B.adj 1 c).mp (uses_legal g.symm qleg u) with h|h|h
      · exact (nozero 1 (h ▸ u)).elim
      · exact .inl h
      · exact .inr h)
  obtain ⟨a43,m4⟩ := CubicTrap.PentagonFactor.forced_two (a:=B.f 3) (b:=g.mate (B.f 4)) qnd
    (covers run last n4) (inner (by decide)) (by
      intro c u
      rcases (B.adj 4 c).mp (uses_legal g.symm qleg u) with h|h|h
      · exact .inl h
      · exact (nozero 4 (h ▸ u)).elim
      · exact .inr h)
  have neutral {x y : α} (edge : e (B.f 0) x=true) (dir : CubicTrap.PentEscape.Next q x y)
      (xz : g.mate x≠B.f 0) (xy : g.mate x≠y) : Uses q y (g.mate y) := by
    obtain ⟨T,turn,tip,bal⟩ := CubicTrap.PentEscape.can_turn last edge dir
    have eqv := matchCount_neutral g.mate g.invol bal xz xy
    have used := matched (run.tail turn) tip eqv
    have keep := (neutral_right g qleg turn eqv.symm).1
    have markedY := (marked_pair g.mate g.invol y (g.mate y)).mpr rfl
    have member : s(y,g.mate y)∈matchingEdges g.mate T := Multiset.mem_filter.mpr ⟨used,markedY⟩
    rw [←keep] at member
    exact (Multiset.mem_filter.mp member).1
  have not23 : ¬Uses q (B.f 2) (B.f 3) := by
    intro ed
    rcases CubicTrap.PentagonFactor.used_oriented ed with front|back
    · have dir := CubicTrap.PentagonFactor.prior_edge qnd (d (by decide : (1:Fin 5)≠3)) (uses_symm a12) front
      have m2 := neutral n1 dir (B.external 1 0) (B.external 1 2)
      exact (neighbors_of_two qnd (d (by decide)) (uses_symm a12) ed m2).elim (B.external 2 1) (B.external 2 3)
    · have dir := CubicTrap.PentagonFactor.prior_edge qnd (d (by decide : (4:Fin 5)≠2)) (uses_symm a43) back
      have m3 := neutral n4 dir (B.external 4 0) (B.external 4 3)
      exact (neighbors_of_two qnd (d (by decide)) (uses_symm a43) (uses_symm ed) m3).elim (B.external 3 4) (B.external 3 2)
  have m2 := (CubicTrap.PentagonFactor.forced_two (a:=B.f 1) (b:=g.mate (B.f 2)) qnd
    (uses_mem_right a12) (inner (by decide)) (by
      intro c u
      rcases (B.adj 2 c).mp (uses_legal g.symm qleg u) with h|h|h
      · exact .inl h
      · exact (not23 (h ▸ u)).elim
      · exact .inr h)).2
  have m3 := (CubicTrap.PentagonFactor.forced_two (a:=B.f 4) (b:=g.mate (B.f 3)) qnd
    (uses_mem_right a43) (inner (by decide)) (by
      intro c u
      rcases (B.adj 3 c).mp (uses_legal g.symm qleg u) with h|h|h
      · exact (not23 (uses_symm (h ▸ u))).elim
      · exact .inl h
      · exact .inr h)).2
  refine ⟨q,z,run,zt,maximal,?_⟩
  intro i
  fin_cases i <;> assumption

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.rooted_saturated_block
