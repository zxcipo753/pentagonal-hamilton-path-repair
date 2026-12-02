import ChordRepresentatives
import ChordClass

namespace CubicTrap.SwitchGeometry
open Posa PosaExchange SharpRepair Alternating ExchangeGeometry
variable {α : Type} {e : α → α → Bool}

/-- Each end contributes at most two representative target paths, one per
available first chord. Other new targets are at most one rotation away. -/
theorem rooted_two_choices [DecidableEq α]
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u, e u u=false)
    (tri : ∀ u v w, e u v=true → e v w=true → ¬e w u=true)
    (neighbors : α → List α) (nb : ∀ u v, v∈neighbors u ↔ e u v=true)
    (degree : ∀ u, (neighbors u).length≤3)
    {p : List α} {r z back : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z) (pred : Uses p z back) : RootCover e p r z := by
  apply root_cover_of_chords (neighbors z) (degree z) ((nb _ _).mpr (uses_legal sym lp pred))
    (fun q a => Via p q z a)
  · intro q qt _
    obtain ⟨a,za,ne,w⟩ := select_chord sym ir tri nd lp ph pz qt pred
    exact ⟨a,(nb _ _).mpr za,ne,w⟩
  · intro q t a qt tt oq ot qw tw
    rcases chord_equivalent sym sub nd lp ph pz qt tt oq ot qw tw with rfl|step
    · exact ⟨0,by decide,.inl .start⟩
    · exact ⟨1,le_rfl,.inl (.right .start step)⟩

/-- At most four legal two-edge exchanges suffice to test all full-protocol
outcomes from one fixed ordering. A new target has an orientation within
one rotation of one of their results. -/
theorem four_switch_representatives [DecidableEq α]
    (sym : ∀ u v, e u v=true → e v u=true) (sub : Subcubic e) (ir : ∀ u, e u u=false)
    (tri : ∀ u v w, e u v=true → e v w=true → ¬e w u=true)
    (square : SquareFree (fun x y => e x y=true))
    (neighbors : α → List α) (nb : ∀ u v, v∈neighbors u ↔ e u v=true)
    (degree : ∀ u, (neighbors u).length≤3)
    {p : List α} {r z u v : α} (nd : p.Nodup) (lp : p.Chain' (fun x y => e x y=true))
    (ph : p.head?=some r) (pz : p.getLast?=some z) (apart : r≠z)
    (left : Uses p r u) (right : Uses p z v) : FourCover e p := by
  apply four_cover_of_root_covers sym sub ir tri square neighbors nb degree nd lp ph pz apart left right
  · exact rooted_two_choices sym sub ir tri neighbors nb degree nd lp ph pz right
  · exact rooted_two_choices sym sub ir tri neighbors nb degree (List.nodup_reverse.mpr nd)
      (List.chain'_reverse.mpr (lp.imp (fun _ _ h => sym _ _ h)))
      (by simpa only [List.head?_reverse] using pz) (by simpa only [List.getLast?_reverse] using ph)
      (by simpa only [Uses,reverse_edges] using left)

end CubicTrap.SwitchGeometry
#print axioms CubicTrap.SwitchGeometry.four_switch_representatives
