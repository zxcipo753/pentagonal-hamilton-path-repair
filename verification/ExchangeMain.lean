import CostBounds
import DoubleShortcut
import StripWitness
import ReachPath
import Structure
import Coexistence

/-! Uniform lower and upper bounds on the cost of a final exchange. -/
namespace PosaExchange
open CubicTrap CubicTrap.TwoExchange Posa

/-- Any number of rotations, then a single edge replacement on the same
support, ending with an ordering to which v can be attached. -/
def CanRepair {m : ℕ} (p : List (V m)) (v : V m) (k : ℕ) : Prop :=
  ∃ r q, Reach adj p r ∧ r.Perm q ∧ q.Chain' (fun x y => adj x y = true) ∧
    AtMost k r q ∧ exposes v q

theorem witness_order (t : ℕ) : (TwoExchange.witness t).length = 72*t+155 := by
  simp [TwoExchange.witness,seed,sharp_length,middle_length]
  omega

/-- The host is a finite connected cubic vertex-transitive bipartite graph
with an explicit Hamilton cycle. -/
theorem host_properties (t : ℕ) :
    Fintype.card (V (modulus t)) = 72*t+156 ∧ (graph (modulus t)).Connected ∧
    (∀ x, (graph (modulus t)).degree x = 3) ∧
    (∀ x y, ∃ φ : graph (modulus t) ≃g graph (modulus t), φ x = y) ∧
    (∃ c : V (modulus t) → ZMod 2, ∀ x y, adj x y = true → c x ≠ c y) ∧
    (∃ f : Fin (6*modulus t) ≃ V (modulus t), ∀ i, adj (f i) (f (i+1)) = true) := by
  have ev : 2 ∣ modulus t := ⟨6*t+13,by unfold modulus; omega⟩
  refine ⟨?_,connected _,degree_three _,vertex_transitive _,⟨vertexColor ev, fun _ _ h => validColor ev h⟩,
    hamiltonCycle (by unfold modulus; omega)⟩
  simp [V,Fintype.card_prod,ZMod.card,modulus]; omega

theorem linear_lower (t k : ℕ) (h : CanRepair (TwoExchange.witness t) (hole t) k) : 3*t+1 ≤ k := by
  obtain ⟨r,q,hr,hperm,hq,hex,ex⟩ := h
  obtain ⟨ha,hb⟩ := reachable_endpoints t r hr
  have hlen := ((reach_perm hr).symm.trans hperm).length_eq
  rw [witness_order] at hlen
  exact required_exchange t k (hole_val t)
    (reach_path (fun _ _ h => adj_symm h) (strip_witness t).2.1 hr) hq hperm
    (by omega) ha hb ex hex

/-- At t=1 there are 228 vertices; not even an exchange of three edges suffices. -/
theorem explicit_counterexample : ¬ CanRepair (TwoExchange.witness 1) (hole 1) 2 := by
  intro h
  have := linear_lower 1 2 h
  omega

theorem no_constant_budget (k : ℕ) : ∃ t, ¬ CanRepair (TwoExchange.witness t) (hole t) k := by
  refine ⟨k, fun h => ?_⟩
  have := linear_lower k k h
  omega

theorem linear_upper (t : ℕ) : CanRepair (TwoExchange.witness t) (hole t) (72*t+154) := by
  obtain ⟨hn,_,hs⟩ := strip_witness t
  obtain ⟨f,hf⟩ := hamiltonCycle (m := modulus t) (by unfold modulus; omega)
  obtain ⟨q,hperm,_,hc,_,_,hne⟩ := oneMissingSameSupport (E := fun x y => adj x y = true) f hf hn _ hs
  refine ⟨_,q,.start,hperm.symm,hc.tail,?_,?_⟩
  · have h := replace_all hperm.symm
    simpa [witness_order] using h
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr (hne (by unfold modulus; omega)))
    exact .inl ⟨a,ha,(List.chain'_cons'.mp hc).1 a ha⟩

end PosaExchange

#print axioms PosaExchange.host_properties
#print axioms CubicTrap.TwoExchange.strip_witness
#print axioms CubicTrap.TwoExchange.reachable_endpoints
#print axioms PosaExchange.endpoint_bound
#print axioms PosaExchange.linear_lower
#print axioms PosaExchange.linear_upper
#print axioms PosaExchange.no_constant_budget
#print axioms PosaExchange.explicit_counterexample
#print axioms PosaExchange.two_repair_at_hole
#print axioms PosaExchange.double_shortcut
#print axioms PosaExchange.closed_one_exchange
