import CyclicLadder
import LadderCompletion

namespace CubicTrap.Alternating.CyclicLadder
open Posa PosaExchange

/-- With any chosen missing vertex, a path on all other vertices of an
m-column cyclic ladder can be completed after at most m-2 rotations. -/
theorem complete (m : ℕ) (hm : 3 ≤ m) (σ : ZMod m → Bool) (v : Vertex m)
    (p : List (Vertex m)) (simple : p.Nodup)
    (legal : p.Chain' (fun x y => adj σ x y = true)) (support : ∀ x, x ∈ p ↔ x ≠ v) :
    ∃ q n, n ≤ m-2 ∧ Rotations (adj σ) n p q ∧
      (HamiltonOrdering (adj σ) (v :: q) ∨ HamiltonOrdering (adj σ) (q ++ [v])) := by
  obtain ⟨q,z,n,hn,hq,endz,edge⟩ := ladder_escape_counted (frame hm σ v) p simple legal support
  have perm := reach_perm hq.reach
  exact ⟨q,n,by omega,hq, complete_at_end (symm σ) (perm.nodup_iff.mpr simple)
    (reach_path (symm σ) legal hq.reach) (fun x => perm.mem_iff.trans (support x)) endz edge⟩

end CubicTrap.Alternating.CyclicLadder
#print axioms CubicTrap.Alternating.CyclicLadder.complete
