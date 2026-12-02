import Structure
import Sharp
import Hamilton
import Escape
import DeleteVertex
import SharpEscape

/-! Headline results in the same finite, connected, cubic vertex-transitive graph. -/
namespace CubicTrap
open Posa

theorem order (m : ℕ) [NeZero m] : Fintype.card (V m) = 6*m := by
  simp [V, ZMod.card, Nat.mul_comm]

theorem host (m : ℕ) [NeZero m] :
    (graph m).Connected ∧ (∀ x, (graph m).degree x = 3) ∧
    (∀ x y, ∃ φ : graph m ≃g graph m, φ x = y) :=
  ⟨connected m, degree_three m, vertex_transitive m⟩

private theorem one_hole {W : Type*} [Fintype W] [DecidableEq W] {p : List W}
    (hp : p.Nodup) (hlen : p.length + 1 = Fintype.card W) :
    ∃ u, ∀ x, x ∈ p ↔ x ≠ u := by
  have hc : p.toFinsetᶜ.card = 1 := by
    rw [Finset.card_compl,List.toFinset_card_of_nodup hp]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
  refine ⟨u, fun x => ?_⟩
  have hx : x ∉ p ↔ x = u := by
    change ¬ x ∈ p ↔ x = u
    simpa using (show x ∈ p.toFinsetᶜ ↔ x ∈ ({u} : Finset W) by rw [hu])
  tauto

/-- Every vertex deletion has a spanning path whose entire ambient rotation
component avoids both kinds of one-step extension. -/
theorem trapped_after_deleting (t : ℕ) (v : V (6*t+20)) :
    ∃ p : List (V (6*t+20)), p.Nodup ∧
      p.Chain' (fun x y => adj x y = true) ∧ (∀ x, x ∈ p ↔ x ≠ v) ∧ Trapped adj p := by
  let m := 6*t+20
  letI : NeZero (6*t+20) := ⟨by omega⟩
  obtain ⟨hn, hpath, _, hlen, htrap⟩ := sharpCounterexample t
  obtain ⟨u,hu⟩ := one_hole hn (hlen.trans (order (6*t+20)).symm)
  obtain ⟨φ, hv⟩ := vertex_transitive m u v
  have hom (x y : V m) (h : adj x y = true) : adj (φ x) (φ y) = true :=
    φ.map_rel_iff.mpr h
  refine ⟨(sharpWitness t).map φ, hn.map φ.injective,
    List.chain'_map_of_chain' _ (fun _ _ h => hom _ _ h) hpath, ?_, ?_⟩
  · intro x
    constructor
    · rintro hx heq
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hx
      exact (hu z).mp hz (φ.injective (he.trans (heq.trans hv.symm)))
    · intro hx
      obtain ⟨z,rfl⟩ := φ.surjective x
      exact List.mem_map.mpr ⟨z, (hu z).mpr (fun h => hx (h ▸ hv)), rfl⟩
  · apply map_trapped _ _ _ _ htrap (fun _ _ _ _ h => φ.injective h) hom
    intro x y h
    obtain ⟨z,rfl⟩ := φ.surjective y
    exact ⟨z, φ.map_rel_iff.mp h, rfl⟩
/-- Competing Hamilton paths on the vertex deletion cannot be connected by
rotations, even if the target path may be read in either direction. -/
theorem deletion_components (t : ℕ) (v : V (6*t+20)) :
    ∃ p q : List (V (6*t+20)),
      p.Nodup ∧ p.Chain' (fun x y => adj x y = true) ∧
      (∀ x, x ∈ p ↔ x ≠ v) ∧ Trapped adj p ∧ q.Perm p ∧
      (v :: q).Nodup ∧ (v :: q).Chain' (fun x y => adj x y = true) ∧
      (q ++ [v]).Chain' (fun x y => adj x y = true) ∧
      ¬ Reach adj p q ∧ ¬ Reach adj p q.reverse := by
  letI : NeZero (6*t+20) := ⟨by omega⟩
  obtain ⟨p,hn,hpath,hs,ht⟩ := trapped_after_deleting t v
  obtain ⟨f,hf⟩ := hamiltonCycle (m := 6*t+20) (by omega)
  obtain ⟨q,hperm,hnd,hl,hr,_,hne⟩ := oneMissingSameSupport (E := fun x y => adj x y = true) f hf hn v hs
  refine ⟨p,q,hn,hpath,hs,ht,hperm,hnd,hl,hr,?_,?_⟩
  all_goals
    have hq := hne (by omega)
    have hv := (List.nodup_cons.mp hnd).1
    obtain hempty | ⟨l,z,rfl⟩ := List.eq_nil_or_concat q
    · exact (hq hempty).elim
    have hedge : adj z v = true :=
      (List.chain'_append.mp hr).2.2 z (by simp) v (by simp)
    intro reach
    first
    | exact hv ((ht _ reach).1 z (by simp) v hedge)
    | exact hv (by simpa using (ht _ reach).2 z (by simp) v hedge)

end CubicTrap

#print axioms CubicTrap.host
#print axioms CubicTrap.counterexample
#print axioms CubicTrap.nearSpanningCounterexample
#print axioms CubicTrap.sharpCounterexample
#print axioms CubicTrap.validColor
#print axioms CubicTrap.hamiltonCycle
#print axioms CubicTrap.deletion_components
#print axioms CubicTrap.same_support_extension
#print axioms CubicTrap.two_edge_repair
#print axioms CubicTrap.SharpRepair.ten_rotations
#print axioms CubicTrap.SharpRepair.two_edge_exchange
#print axioms CubicTrap.SharpRepair.hamilton_repair
