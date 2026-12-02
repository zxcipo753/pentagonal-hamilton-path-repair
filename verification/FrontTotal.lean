import FrontComponents
import FrontQuant

namespace CubicTrap.Alternating
open Posa PosaExchange

/-- One endpoint extension with its rotation cost. -/
inductive CountedStep {α : Type} (e : α → α → Bool) (p : List α) : ℕ → List α → Prop where
  | left {q z w k} : Rotations e k p q → q.head? = some z → w ∉ q → e w z = true →
      CountedStep e p k (w :: q)
  | right {q z w k} : Rotations e k p q → q.getLast? = some z → w ∉ q → e z w = true →
      CountedStep e p k (q ++ [w])

/-- The two indices count the vertex additions and the individual rotations. -/
inductive CountedTrace {α : Type} (e : α → α → Bool) : List α → ℕ → ℕ → List α → Prop where
  | done (p) : CountedTrace e p 0 0 p
  | more {p q r a k j} : CountedStep e p k q → CountedTrace e q a j r →
      CountedTrace e p (a+1) (k+j) r

variable {α : Type} {e : α → α → Bool}

theorem CountedStep.erase {p q : List α} {k : ℕ} (h : CountedStep e p k q) :
    ExtensionStep e p q := by
  cases h with
  | left rot head fresh adj => exact .left rot.reach head fresh adj
  | right rot last fresh adj => exact .right rot.reach last fresh adj

theorem CountedTrace.erase {p q : List α} {a k : ℕ} (h : CountedTrace e p a k q) :
    ExtensionTrace e p a q := by
  induction h with
  | done => exact .done _
  | more step _ ih => exact .more step.erase ih

private theorem double_triangle_succ (k : ℕ) :
    (k+1)*((k+1)-1) = k*(k-1)+2*k := by
  cases k with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel, Nat.succ_sub_one]; ring

/-- Starting at any nonempty simple path on k vertices of an n-vertex
connected square-factor graph, a Hamilton path can be reached with exactly
n-k vertex additions and at most n(n-1)-k(k-1) individual rotations. -/
theorem square_factor_hamilton_cost [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (conn : G.Connected) (g : SquareSystem (fun u v => decide (G.Adj u v))) (p : List α)
    (nonempty : p ≠ []) (nd : p.Nodup) (legal : p.Chain' (fun u v => decide (G.Adj u v) = true)) :
    ∃ q k, CountedTrace (fun u v => decide (G.Adj u v)) p (Fintype.card α-p.length) k q ∧
      HamiltonOrdering (fun u v => decide (G.Adj u v)) q ∧
      k + p.length*(p.length-1) ≤ Fintype.card α*(Fintype.card α-1) := by
  classical
  by_cases full : ∀ x : α, x ∈ p
  · have cover : p.toFinset = Finset.univ := by ext x; simp [full x]
    have plen : p.length = Fintype.card α := by
      rw [← List.toFinset_card_of_nodup nd,cover,Finset.card_univ]
    exact ⟨p,0,by simpa [plen] using (CountedTrace.done (e := fun u v => decide (G.Adj u v)) p),
      ⟨nd,legal,full⟩,by simp [plen]⟩
  · push_neg at full
    obtain ⟨v,hv⟩ := full
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil p nonempty
    obtain ⟨walk⟩ := conn.preconnected u v
    obtain ⟨d,_,hd,hd'⟩ := walk.exists_boundary_dart {x | x ∈ p} hu hv
    obtain ⟨r,z,w,k,bound,rot,endpoint,out,adj⟩ := square_factor_extend_bounded g p nd legal
      ⟨d.fst,hd,d.snd,hd',decide_eq_true d.adj⟩
    have fresh : w ∉ r := fun h => out ((reach_perm rot.reach).mem_iff.mp h)
    obtain ⟨s,step⟩ : ∃ s, CountedStep (fun u v => decide (G.Adj u v)) p k s := by
      rcases endpoint with head|last
      · exact ⟨_,.left rot head fresh (g.sym _ _ adj)⟩
      · exact ⟨_,.right rot last fresh adj⟩
    obtain ⟨length,ns,ls⟩ := step.erase.properties g.sym nd legal
    have nes : s ≠ [] := by intro h; rw [h] at length; simp at length
    have card := ns.length_le_card
    obtain ⟨q,j,trace,hq,total⟩ := square_factor_hamilton_cost G conn g s nes ns ls
    have deficit : Fintype.card α - p.length = (Fintype.card α - s.length) + 1 := by omega
    refine ⟨q,k+j,deficit ▸ CountedTrace.more step trace,hq,?_⟩
    rw [length,double_triangle_succ] at total
    omega
termination_by Fintype.card α - p.length
decreasing_by omega

end CubicTrap.Alternating
#print axioms CubicTrap.Alternating.square_factor_hamilton_cost
