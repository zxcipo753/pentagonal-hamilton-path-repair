import ExchangeMain
import Mathlib.Data.List.Permutation

/-! If an exchange is required to remove exactly two distinct old edges,
the three-vertex path in the complete graph on four vertices is an obstruction. -/
namespace CubicTrap.ExactTwoK4
open Posa SharpRepair

def seed : List (Fin 4) := [0,1,2]
def adj (x y : Fin 4) : Bool := decide (x ≠ y)

theorem host : (⊤ : SimpleGraph (Fin 4)).Connected ∧
    (∀ x : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree x = 3) ∧
    (∀ x y : Fin 4, ∃ f : (⊤ : SimpleGraph (Fin 4)) ≃g ⊤, f x = y) ∧
    (∀ x y, adj x y = true ↔ (⊤ : SimpleGraph (Fin 4)).Adj x y) := by
  refine ⟨SimpleGraph.top_connected, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp
  · exact ⟨SimpleGraph.Iso.completeGraph (Equiv.swap x y), Equiv.swap_apply_left x y⟩
  · simp [adj,SimpleGraph.top_adj]

theorem seed_path : seed.Nodup ∧ seed.Chain' (fun x y => adj x y = true) ∧
    ∀ x : Fin 4, x ∈ seed ↔ x ≠ 3 := by decide

private theorem edge_table : seed.permutations'.all (fun p =>
    seed.permutations'.all (fun q => decide ((edges p - edges q).card ≤ 1))) = true := by decide

/-- Every support-preserving exchange following any rotations removes at most
one old edge. The missing vertex is already adjacent to both ends of the seed. -/
theorem at_most_one {p q : List (Fin 4)} (pre : Reach adj seed p) (same : p.Perm q) :
    (edges p - edges q).card ≤ 1 := by
  have hp := reach_perm pre
  have hq := same.symm.trans hp
  have row := List.all_eq_true.mp edge_table p (List.mem_permutations'.mpr hp)
  exact of_decide_eq_true (List.all_eq_true.mp row q (List.mem_permutations'.mpr hq))

theorem exact_two_impossible : ¬ ∃ p q : List (Fin 4), Reach adj seed p ∧
    p.Perm q ∧ (edges p - edges q).card = 2 := by
  rintro ⟨p,q,pre,same,two⟩
  have := at_most_one pre same
  omega

/-- Literal set difference gives the same obstruction even if costs are
defined on edge sets rather than on the edge multisets of the ordering. -/
theorem lost_distinct_edges {p q : List (Fin 4)} (pre : Reach adj seed p) (same : p.Perm q) :
    ((edges p).toFinset \ (edges q).toFinset).card ≤ 1 := by
  have table : seed.permutations'.all (fun a => seed.permutations'.all (fun b =>
      decide (((edges a).toFinset \ (edges b).toFinset).card ≤ 1))) = true := by decide
  have hp := reach_perm pre
  have row := List.all_eq_true.mp table p (List.mem_permutations'.mpr hp)
  exact of_decide_eq_true (List.all_eq_true.mp row q (List.mem_permutations'.mpr (same.symm.trans hp)))

theorem immediately_spanning : ((3 : Fin 4) :: seed).Nodup ∧
    ((3 : Fin 4) :: seed).Chain' (fun x y => adj x y = true) ∧
    ∀ x : Fin 4, x ∈ (3 : Fin 4) :: seed := by decide

end CubicTrap.ExactTwoK4
#print axioms CubicTrap.ExactTwoK4.exact_two_impossible
