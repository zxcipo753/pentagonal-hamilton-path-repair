import FrontSquareModel
import RestoreMarks
import HoleCoreCycles

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private from_mark from HoleCoverage
open private oldEnds markAt from HoleNeighborhood
open private core_iff from HoleDegree
open private suppress_map from HoleOriginal
variable {α β : Type} {K : α → α → Bool} {μ : Sym2 α → Option β}

/-- The middle exchange retains every marked edge on both sides.
There is only one final objective: a rotation omitting a marked edge. -/
def SealedTest (K : α → α → Bool) (μ : Sym2 α → Option β) (k : ℕ) (s : List α) : Prop :=
  ∃ a b : List α, Reach K s a ∧ Covers μ a ∧ a.Perm b ∧
    b.Chain' (fun x y => K x y=true) ∧ AtMost k a b ∧ Covers μ b ∧ Drops K μ b

theorem assigned_iff_sealed (sys : MarkSystem K μ) (labels : ∀ i,∃ f,μ f=some i)
    {s : List α} {k} (nd : s.Nodup) (span : ∀ x,x∈s) (nonempty : s≠[])
    (legal : s.Chain' (fun x y => K x y=true)) (keep : Covers μ s) :
    AssignedTest K μ k s ↔ SealedTest K μ k s := by
  constructor
  · rintro (exit|⟨a,b,x,z,l,r,pre,ca,ab,lb,cost,first,last,assigned,goal⟩)
    · exact ⟨s,s,.start,keep,.refl _,legal,⟨edges s,0,0,by simp,by simp,by simp,by simp⟩,keep,exit⟩
    · have sb := (reach_perm pre).symm.trans ab
      obtain ⟨c,ac,lc,bc,cc,rev,drop⟩ := normalize_assigned sys ca ab (sb.nodup_iff.mp nd)
        lb (fun v => sb.mem_iff.mp (span v)) cost first last assigned
      refine ⟨a,c,pre,ca,ac,lc,bc,cc,?_⟩
      rcases goal with cap|⟨d,bd,missing⟩
      · obtain ⟨d,step,miss⟩ := drop cap
        exact ⟨d,step.reach,miss⟩
      · exact ⟨d,tailReach rev.reach bd,missing⟩
  · rintro ⟨a,b,pre,ca,ab,lb,cost,cb,drop⟩
    have sb := (reach_perm pre).symm.trans ab
    have bn : b≠[] := by rintro rfl; exact nonempty (List.perm_nil.mp sb)
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr bn)
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr bn)
    refine .inr ⟨a,b,x,z,none,none,pre,ca,ab,lb,cost,hx,hz,?_,.inr drop⟩
    refine ⟨fun i => ?_,by simp,by simp,by simp⟩
    obtain ⟨f,mark⟩ := labels i
    have present : ∃ g,g∈edges b ∧ μ g=some i := ⟨f,cb f (by simp [mark]),mark⟩
    simp [present]

variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

theorem core_mark_system [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5 ≤ G.egirth) : MarkSystem (core G h) (mark G h) where
  symmetric := by
    intro a b e
    simpa [core,Sym2.eq_swap,G.adj_comm] using e
  loopless := loopless G h
  edge := fun x y i lab => (core_iff G h x y).mpr (.inr ⟨i,from_mark G h lab⟩)
  matching := fun _ _ _ _ _ => marks_disjoint G h large
  unique := unique_mark G h cub

private theorem has_label [Fintype V] [DecidableRel G.Adj] (cub : ∀ v,G.degree v=3)
    (large : 5 ≤ G.egirth) (i : New G h) : ∃ f, mark G h f=some i := by
  obtain ⟨a,b,ab,adj⟩ := oldEnds G h cub large i
  exact ⟨s(a,b),markAt G h large ab ((adj a.val).mpr (.inr (.inl rfl))).symm
    ((adj b.val).mpr (.inr (.inr rfl)))⟩

/-- Full original protocol for every exchange budget, with the terminal
cases eliminated. Both central core orderings contain all three marks. -/
theorem original_protocol_iff_sealed [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) {k : ℕ} {p : List V}
    (nd : p.Nodup) (leg : p.Chain' G.Adj) (support : ∀ v,v∈p ↔ v≠h)
    {x z : V} (fx : p.head?=some x) (lz : p.getLast?=some z)
    (outsideX : ¬G.Adj h x) (outsideZ : ¬G.Adj h z) :
    ExchangeRepair G h k p ↔ SealedTest (core G h) (mark G h) k (suppressedOrder G h p) := by
  rw [original_protocol_iff_assigned G h cub large nd leg support fx lz outsideX outsideZ]
  obtain ⟨s,rfl⟩ := encode_path G h p (fun mem => (support h).mp mem rfl)
  rw [suppress_map]
  have sn : s.Nodup := nd.of_map _
  have sl : s.Chain' (fun u v => raw G h u v=true) := ((List.chain'_map _).mp leg).imp
    (fun _ _ a => by unfold raw; simpa only [decide_eq_true_eq] using a)
  have full (t : Tag (Old G h) (New G h)) : t∈s := by
    obtain ⟨u,mem,eqv⟩ := List.mem_map.mp ((support _).mpr (vertex_ne G h t))
    exact vertex_inj G h eqv ▸ mem
  have ne : s≠[] := by rintro rfl; simp at fx
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have ux : vertex G h u=x := by rw [List.head?_map,hu] at fx; exact Option.some.inj fx
  have vz : vertex G h v=z := by rw [List.getLast?_map,hv] at lz; exact Option.some.inj lz
  cases u with
  | inr i => exact (outsideX (ux ▸ i.property)).elim
  | inl a =>
    cases v with
    | inr i => exact (outsideZ (vz ▸ i.property)).elim
    | inl b =>
      have recoverP := recover (model G h large) sn sl hu hv
      have keep := covers_of_tags (p:=project s) (unique_mark G h cub)
        (fun i => by rw [recoverP]; exact full (.inr i))
      have spans (w : Old G h) : w ∈ project s := by
        apply (old_occurs (project s) w).mp
        rw [recoverP]
        exact full _
      have n := (List.Nodup.filterMap (f:=old?) (fun x y z hx hy => by cases x <;> cases y <;> simp_all [old?])
        sn)
      have lg := (cap_normal_form G h large sn sl (full (.inl a))).2
      exact assigned_iff_sealed (core_mark_system G h cub large) (has_label G h cub large)
        n spans (by rintro bad; simpa [bad] using spans a) lg keep

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.original_protocol_iff_sealed
