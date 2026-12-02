import HoleEquivalence

namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange
variable {V : Type} (G : SimpleGraph V) (h : V)
open scoped Classical

/-- Contract the original ordering by dropping the hole and its neighbours. -/
noncomputable def suppressedOrder (p : List V) : List (Old G h) :=
  p.filterMap fun v => if hv : v≠h ∧ ¬G.Adj h v then some ⟨v,hv⟩ else none

private theorem suppress_map (p : List (Tag (Old G h) (New G h))) :
    suppressedOrder G h (p.map (vertex G h))=project p := by
  classical
  induction p with
  | nil => rfl
  | cons t p ih =>
    cases t with
    | inl a => simpa [suppressedOrder,project,old?,vertex,a.property] using congrArg (a::·) ih
    | inr i =>
      have no : ¬(i.val≠h ∧ ¬G.Adj h i.val) := fun k => k.2 i.property
      change List.filterMap _ (i.val::p.map (vertex G h))=List.filterMap old? (.inr i::p)
      rw [List.filterMap_cons]
      simp only [dif_neg no,List.filterMap_cons,old?]
      exact ih

/-- The full protocol in the original finite graph equals the test in the
smaller graph using its three labelled edges. The input is an ordinary
list of vertices in G, with no tags, encoding or extra core data required. -/
theorem original_protocol_iff [Fintype V] [DecidableRel G.Adj]
    (cub : ∀ v,G.degree v=3) (large : 5≤G.egirth) {k : ℕ} {p : List V}
    (nd : p.Nodup) (leg : p.Chain' G.Adj) (support : ∀ v,v∈p ↔ v≠h)
    {x z : V} (fx : p.head?=some x) (lz : p.getLast?=some z)
    (outsideX : ¬G.Adj h x) (outsideZ : ¬G.Adj h z) :
    ExchangeRepair G h k p ↔ CoreTest (core G h) (mark G h) k (suppressedOrder G h p) := by
  classical
  obtain ⟨s,rfl⟩ := encode_path G h p (fun mem => (support h).mp mem rfl)
  have sn : s.Nodup := nd.of_map _
  have sl : s.Chain' (fun u v => raw G h u v=true) := ((List.chain'_map _).mp leg).imp
    (fun _ _ a => by unfold raw; simpa only [decide_eq_true_eq] using a)
  have span (t : Tag (Old G h) (New G h)) : t∈s := by
    obtain ⟨u,mem,eqv⟩ := List.mem_map.mp ((support _).mpr (vertex_ne G h t))
    exact vertex_inj G h eqv ▸ mem
  have ne : s≠[] := by rintro rfl; simp at fx
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr ne)
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr ne)
  have ux : vertex G h u=x := by rw [List.head?_map,hu] at fx; exact Option.some.inj fx
  have vz : vertex G h v=z := by rw [List.getLast?_map,hv] at lz; exact Option.some.inj lz
  rw [suppress_map]
  cases u with
  | inr i => exact (outsideX (ux ▸ i.property)).elim
  | inl a =>
    cases v with
    | inr i => exact (outsideZ (vz ▸ i.property)).elim
    | inl b => exact protocol_iff_core_test G h cub large sn sl span hu hv

end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.original_protocol_iff
