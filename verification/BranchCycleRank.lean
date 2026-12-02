import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

namespace CubicTrap.PentagonFactor.ShieldPort

open scoped BigOperators

/-- Along a spanning trail only y and d may have degree one. Vertices on
the designated cycle have degree at least two, and, away from H and y,
a third incident edge. Count each possible loss only where it occurs. -/
theorem branch_edge_count_sharp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (y d H : V)
    (noIso : ∀v,1≤G.degree v) (offTips : ∀v,v≠y → v≠d → 2≤G.degree v)
    (core : ∀v∈C,2≤G.degree v) (branches : ∀v∈C,v≠H → v≠y → 3≤G.degree v) :
    2*Fintype.card V+C.card ≤ 2*G.edgeFinset.card+1+
      (if d∈C then 0 else 1)+(if H∈C then 1 else 0) := by
  classical
  let pay (v : V) := (if v=y then 1 else 0 : ℕ) +
    (if d∈C then 0 else if v=d then 1 else 0) +
    (if H∈C then if v=H then 1 else 0 else 0)
  have localBound (v : V) : 2+(if v∈C then 1 else 0) ≤ G.degree v+pay v := by
    by_cases vc : v∈C
    · have base := core v vc
      by_cases vh : v=H
      · subst v
        simp only [pay,vc,if_true] at *
        omega
      by_cases vy : v=y
      · subst v
        simp only [pay,vc,if_true] at *
        omega
      have high := branches v vc vh vy
      simp only [vc,if_true]; omega
    · have one := noIso v
      by_cases vy : v=y
      · subst v
        simp only [pay,vc,if_false,if_true]
        omega
      by_cases vd : v=d
      · subst v
        simp only [pay,vc,if_false,if_true]
        omega
      have two := offTips v vy vd
      simp only [vc,if_false]; omega
  have counted := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun v _=>localBound v)
  have inC : (∑v : V, if v∈C then 1 else 0 : ℕ)=C.card := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
    simp
  have tail : (∑ v : V, if d∈C then 0 else if v=d then 1 else 0 : ℕ)=
      (if d∈C then 0 else 1) := by by_cases hd : d∈C <;> simp [hd]
  have shield : (∑ v : V, if H∈C then if v=H then 1 else 0 else 0 : ℕ)=
      (if H∈C then 1 else 0) := by by_cases hh : H∈C <;> simp [hh]
  simp only [Finset.sum_add_distrib,pay,inC,tail,shield,G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at counted
  omega

/-- The degree excess pays at least one unit per cycle vertex, with at
most three lost to the two trail ends and the protected block. -/
theorem branch_edge_count {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (y d H : V)
    (noIso : ∀v,1≤G.degree v) (offTips : ∀v,v≠y → v≠d → 2≤G.degree v)
    (core : ∀v∈C,2≤G.degree v) (branches : ∀v∈C,v≠H → v≠y → 3≤G.degree v) :
    2*Fintype.card V+C.card ≤ 2*G.edgeFinset.card+3 := by
  classical
  have bound := branch_edge_count_sharp G C y d H noIso offTips core branches
  split at bound <;> split at bound <;> omega

/-- A set-cardinality formulation for an arbitrary finite induced quotient.
Its cycle rank is at least floor(|C|/2) when the support is connected. -/
theorem finite_branch_cycle_rank {V : Type} [Finite V] (G : SimpleGraph V)
    (C : Finset V) (y d H : V) (noIso : ∀v,1≤(G.neighborSet v).ncard)
    (offTips : ∀v,v≠y → v≠d → 2≤(G.neighborSet v).ncard)
    (core : ∀v∈C,2≤(G.neighborSet v).ncard)
    (branches : ∀v∈C,v≠H → v≠y → 3≤(G.neighborSet v).ncard) :
    2*Nat.card V+C.card ≤ 2*Nat.card G.edgeSet+3 ∧
      C.card/2 ≤ Nat.card G.edgeSet+1-Nat.card V ∧
      (Nat.card G.edgeSet≤Nat.card V → C.card≤3) := by
  classical
  letI := Fintype.ofFinite V
  have deg (v) : (G.neighborSet v).ncard=G.degree v := Set.ncard_eq_toFinset_card' _
  have bound := branch_edge_count G C y d H (fun v=>deg v ▸ noIso v)
    (fun v vy vd=>deg v ▸ offTips v vy vd) (fun v vc=>deg v ▸ core v vc)
    (fun v vc vh vy=>deg v ▸ branches v vc vh vy)
  simp only [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  omega

end CubicTrap.PentagonFactor.ShieldPort
#print axioms CubicTrap.PentagonFactor.ShieldPort.branch_edge_count_sharp
#print axioms CubicTrap.PentagonFactor.ShieldPort.branch_edge_count
#print axioms CubicTrap.PentagonFactor.ShieldPort.finite_branch_cycle_rank
