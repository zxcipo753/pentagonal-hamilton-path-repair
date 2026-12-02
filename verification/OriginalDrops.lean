import SealedSwitch
import PaletteEnd
import LadderCompletion
namespace CubicTrap.HoleSubdivision.HoleGraph
open Posa PosaExchange SharpRepair Alternating PentagonFactor
open private suppress_map from HoleOriginal
variable {V : Type} (G : SimpleGraph V) (h : V)

/-- The original, vertex-labelled near-spanning path drops a core mark by
rotations alone precisely when it admits a rotation-only Hamilton repair. -/
theorem original_rotation_marks [Fintype V] [DecidableRel G.Adj]
    (cub : ∀v,G.degree v=3) (large : 5≤G.egirth) {p : List V}
    (nd : p.Nodup) (leg : p.Chain' G.Adj) (support : ∀v,v∈p ↔ v≠h)
    {x z : V} (fx : p.head?=some x) (lz : p.getLast?=some z)
    (outsideX : ¬G.Adj h x) (outsideZ : ¬G.Adj h z) :
    HamiltonRepair G h p ↔ Drops (core G h) (mark G h) (suppressedOrder G h p) := by
  obtain ⟨s,rfl⟩ := encode_path G h p (fun mem => (support h).mp mem rfl)
  rw [suppress_map]
  have sn : s.Nodup := nd.of_map _
  have sl : s.Chain' (fun a b => raw G h a b=true) := ((List.chain'_map _).mp leg).imp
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
    | inl b => exact hamilton_iff_core_omission G h cub large sn sl full hu hv

theorem exposure_hamilton {e : V → V → Bool} (rep : ∀x y,e x y=true ↔ G.Adj x y)
    {p : List V} (nd : p.Nodup) (lg : p.Chain' (fun x y => e x y=true))
    (sup : ∀v,v∈p ↔ v≠h) (hit : RotationExposure e p h) : HamiltonRepair G h p := by
  have sym (x y) (ed : e x y=true) : e y x=true := (rep ..).mpr ((rep ..).mp ed).symm
  have eqv : edge G=e := by
    funext x y
    unfold edge
    by_cases b : e x y=true
    · simp [b,(rep ..).mp b]
    · have neg := (rep x y).not.mp b
      simp [neg,Bool.eq_false_iff.mpr b]
  obtain ⟨q,z,run,ends,touch⟩ := hit
  have pm := reach_perm run
  obtain good|good := complete_at_end sym (pm.nodup_iff.mpr nd) (reach_path sym lg run)
    (fun v => pm.mem_iff.trans (sup v)) ends (sym _ _ touch)
  · exact ⟨q,_,eqv.symm ▸ run,.inl rfl,good.1,good.2.1.imp (fun x y => (rep x y).mp),good.2.2⟩
  · exact ⟨q,_,eqv.symm ▸ run,.inr rfl,good.1,good.2.1.imp (fun x y => (rep x y).mp),good.2.2⟩
end CubicTrap.HoleSubdivision.HoleGraph
#print axioms CubicTrap.HoleSubdivision.HoleGraph.original_rotation_marks
