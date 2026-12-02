import HoleProjection
namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange Alternating
open private map_rightMoves from Transport
variable {V : Type} (G : SimpleGraph V) (h : V)

/-- Decode every rotation of the original vertex ordering, including left
rotations, as a rotation in the tagged copy of the punctured graph. -/
theorem unmap_run {p : List (Tag (Old G h) (New G h))} {q : List V}
    (r : Reach (edge G) (p.map (vertex G h)) q) :
    ∃ t, Reach (raw G h) p t ∧ t.map (vertex G h)=q := by
  have moves (a : List _) : rightMoves (edge G) (a.map (vertex G h)) =
      (rightMoves (raw G h) a).map (List.map (vertex G h)) :=
    map_rightMoves _ _ _ _ (fun _ _ _ _ => rfl)
  generalize hv : p.map (vertex G h) = v at r
  induction r with
  | start => exact ⟨p,.start,hv⟩
  | right prev mv ih =>
    obtain ⟨t,rr,rfl⟩ := ih
    rw [moves] at mv
    obtain ⟨u,step,rfl⟩ := List.mem_map.mp mv
    exact ⟨u,.right rr step,rfl⟩
  | left prev mv ih =>
    obtain ⟨t,rr,rfl⟩ := ih
    rw [←List.map_reverse,moves] at mv
    obtain ⟨u,step,rfl⟩ := List.mem_map.mp mv
    exact ⟨u.reverse,.left rr step,List.map_reverse⟩

private theorem tag_of_adj (a : Tag (Old G h) (New G h))
    (adj : G.Adj h (vertex G h a)) : ∃ m : New G h, a=.inr m := by
  cases a with
  | inl x => exact (x.property.2 adj).elim
  | inr m => exact ⟨m,rfl⟩

/-- Exact correspondence between ordinary rotation-and-endpoint repair and
tagged exposure for a nonempty simple path covering the punctured graph. -/
theorem repair_iff_exposed {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun a b => raw G h a b=true)) (span : ∀ t, t∈p)
    (nonempty : p ≠ []) :
    HamiltonRepair G h (p.map (vertex G h)) ↔ exposed (raw G h) p := by
  refine ⟨?_,exposed_repairs G h nd legal span⟩
  rintro ⟨q,w,rr,tips,_,walk,_⟩
  obtain ⟨t,r,rfl⟩ := unmap_run G h rr
  have tn : t ≠ [] := by
    rintro rfl
    exact nonempty (List.nil_perm.mp (reach_perm r))
  refine ⟨t,r,?_⟩
  rcases tips with rfl|rfl
  · cases pos : t.head? with
    | none => exact (tn (List.head?_eq_none_iff.mp pos)).elim
    | some x =>
      have mem : vertex G h x ∈ (t.map (vertex G h)).head? := by simp [pos]
      have ed := (List.chain'_cons'.mp walk).1 _ mem
      obtain ⟨m,rfl⟩ := tag_of_adj G h x ed
      exact ⟨m,.inl pos⟩
  · cases pos : t.getLast? with
    | none => exact (tn (List.getLast?_eq_none_iff.mp pos)).elim
    | some x =>
      have mem : vertex G h x ∈ (t.map (vertex G h)).getLast? := by simp [pos]
      have ed := (List.chain'_append.mp walk).2.2 _ mem h (by simp)
      obtain ⟨m,rfl⟩ := tag_of_adj G h x ed.symm
      exact ⟨m,.inr pos⟩

/-- For a simple ordering of all vertices except h whose two tips are
non-neighbours of h, rotation-only completion is equivalent to omission of a
marked edge anywhere in the full rotation component of its core projection. -/
theorem hamilton_iff_core_omission [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v=3) (large : 5≤G.egirth)
    {p : List (Tag (Old G h) (New G h))} (nd : p.Nodup)
    (legal : p.Chain' (fun x y => raw G h x y=true)) (span : ∀ t, t∈p)
    {a z : Old G h} (first : p.head?=some (.inl a)) (last : p.getLast?=some (.inl z)) :
    HamiltonRepair G h (p.map (vertex G h)) ↔
      ∃ t, Reach (core G h) (project p) t ∧ ¬Covers (mark G h) t :=
  (repair_iff_exposed G h nd legal span (fun emp => by simp [emp] at first)).trans
    (exposure_iff_core_omission cubic large nd legal (fun m => span (.inr m)) first last)
end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.unmap_run
#print axioms CubicTrap.HoleSubdivision.HoleGraph.repair_iff_exposed
#print axioms CubicTrap.HoleSubdivision.HoleGraph.hamilton_iff_core_omission
