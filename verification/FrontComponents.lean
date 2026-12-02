import FrontSquare
import FrontUnlabelled
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace CubicTrap.Alternating
open Posa PosaExchange

/-- One stage rotates a prescribed path and adds a fresh vertex at its left
or right end. The stored adjacency is in the final path orientation. -/
inductive ExtensionStep {α : Type} (e : α → α → Bool) (p : List α) : List α → Prop where
  | left {q z w} : Reach e p q → q.head? = some z → w ∉ q → e w z = true →
      ExtensionStep e p (w :: q)
  | right {q z w} : Reach e p q → q.getLast? = some z → w ∉ q → e z w = true →
      ExtensionStep e p (q ++ [w])

/-- A sequence starting at the given ordering, with exactly n vertex additions. -/
inductive ExtensionTrace {α : Type} (e : α → α → Bool) : List α → ℕ → List α → Prop where
  | done (p) : ExtensionTrace e p 0 p
  | more {p q r n} : ExtensionStep e p q → ExtensionTrace e q n r →
      ExtensionTrace e p (n+1) r

variable {α : Type} {e : α → α → Bool}

/-- Size and simplicity are maintained at every stage. -/
theorem ExtensionStep.properties {p s : List α} (step : ExtensionStep e p s)
    (sym : ∀ x y, e x y = true → e y x = true) (nd : p.Nodup)
    (legal : p.Chain' (fun u v => e u v = true)) :
    s.length = p.length+1 ∧ s.Nodup ∧ s.Chain' (fun u v => e u v = true) := by
  cases step with
  | left rot head fresh edge =>
    have perm := reach_perm rot
    refine ⟨by simp [perm.length_eq],List.nodup_cons.mpr ⟨fresh,perm.nodup_iff.mpr nd⟩,?_⟩
    apply List.chain'_cons'.mpr
    exact ⟨fun _ hv => (Option.some.inj (head.symm.trans hv)) ▸ edge,reach_path sym legal rot⟩
  | right rot last fresh edge =>
    have perm := reach_perm rot
    refine ⟨by simp [perm.length_eq],?_,?_⟩
    · exact List.nodup_append.mpr ⟨perm.nodup_iff.mpr nd,by simp,by simpa using fresh⟩
    · apply List.chain'_append.mpr
      refine ⟨reach_path sym legal rot,by simp,?_⟩
      intro u hu v hv
      have eu := Option.some.inj (last.symm.trans hu)
      have ev := Option.some.inj hv
      exact eu ▸ ev ▸ edge

private theorem trace_length {p q : List α} {n : ℕ} (h : ExtensionTrace e p n q) :
    p.length+n=q.length := by
  induction h with
  | done => simp
  | more step _ ih =>
    cases step with
    | left rot _ _ _ => simp only [List.length_cons,(reach_perm rot).length_eq] at ih; omega
    | right rot _ _ _ => simp only [List.length_append,List.length_singleton,(reach_perm rot).length_eq] at ih; omega

private theorem cut_of_connected (G : SimpleGraph α) (conn : G.Connected)
    {p : List α} (nonempty : p ≠ []) (out : ∃ w, w ∉ p) :
    ∃ x ∈ p, ∃ y ∉ p, G.Adj x y := by
  obtain ⟨v,hv⟩ := out
  obtain ⟨u,hu⟩ : ∃ u, u ∈ p := by
    cases p with
    | nil => exact (nonempty rfl).elim
    | cons u l => exact ⟨u,.head _⟩
  obtain ⟨walk⟩ := conn.preconnected u v
  obtain ⟨d,_,hd,hd'⟩ := walk.exists_boundary_dart {x | x ∈ p} hu hv
  exact ⟨d.fst,hd,d.snd,hd',d.adj⟩

private theorem step_from_exposed {p q : List α} {z w : α}
    (sym : ∀ x y, e x y = true → e y x = true) (reach : Reach e p q) (endz : IsEnd q z)
    (out : w ∉ p) (adj : e z w = true) : ∃ s, ExtensionStep e p s := by
  have fresh : w ∉ q := fun h => out ((reach_perm reach).mem_iff.mp h)
  rcases endz with head|last
  · exact ⟨_,.left reach head fresh (sym _ _ adj)⟩
  · exact ⟨_,.right reach last fresh adj⟩

private theorem trace_from_step [Fintype α]
    (sym : ∀ x y, e x y = true → e y x = true)
    (step : ∀ p : List α, p ≠ [] → p.Nodup → p.Chain' (fun u v => e u v = true) →
      (∃ x : α, x ∉ p) → ∃ s, ExtensionStep e p s)
    (p : List α) (nonempty : p ≠ []) (nd : p.Nodup) (legal : p.Chain' (fun u v => e u v = true)) :
    ∃ q n, ExtensionTrace e p n q ∧ HamiltonOrdering e q := by
  classical
  by_cases full : ∀ x : α, x ∈ p
  · exact ⟨p,0,.done _,nd,legal,full⟩
  · push_neg at full
    obtain ⟨s,hs⟩ := step p nonempty nd legal full
    obtain ⟨len,ns,ls⟩ := hs.properties sym nd legal
    have ne : s ≠ [] := by intro h; rw [h] at len; simp at len
    have bound := ns.length_le_card
    obtain ⟨q,n,tr,hq⟩ := trace_from_step sym step s ne ns ls
    exact ⟨q,n+1,.more hs tr,hq⟩
termination_by Fintype.card α - p.length
decreasing_by omega

/-- In a connected graph with a spanning square factor, every nonempty proper
simple path admits a rotation sequence and a single vertex addition. -/
theorem square_factor_step (G : SimpleGraph α) [DecidableRel G.Adj] (conn : G.Connected)
    (g : SquareSystem (fun u v => decide (G.Adj u v))) (p : List α) (nonempty : p ≠ [])
    (nd : p.Nodup) (legal : p.Chain' (fun u v => decide (G.Adj u v) = true))
    (out : ∃ y, y ∉ p) : ∃ s, ExtensionStep (fun u v => decide (G.Adj u v)) p s := by
  obtain ⟨x,hx,y,hy,adj⟩ := cut_of_connected G conn nonempty out
  obtain ⟨q,z,w,reach,hz,hw,hzw⟩ := square_factor_extend g p nd legal ⟨x,hx,y,hy,decide_eq_true adj⟩
  exact step_from_exposed g.sym reach hz hw hzw

/-- Starting with the specified path, rotation and one-vertex addition stages
produce a Hamilton ordering after exactly the initial vertex deficit many stages. -/
theorem square_factor_hamilton_trace [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (conn : G.Connected) (g : SquareSystem (fun u v => decide (G.Adj u v))) (p : List α)
    (nonempty : p ≠ []) (nd : p.Nodup) (legal : p.Chain' (fun u v => decide (G.Adj u v) = true)) :
    ∃ q, ExtensionTrace (fun u v => decide (G.Adj u v)) p (Fintype.card α-p.length) q ∧
      HamiltonOrdering (fun u v => decide (G.Adj u v)) q := by
  classical
  obtain ⟨q,n,tr,hq⟩ := trace_from_step g.sym (square_factor_step G conn g) p nonempty nd legal
  have hl := trace_length tr
  have cover : q.toFinset = Finset.univ := by ext x; simp [hq.2.2 x]
  have hlq : q.length = Fintype.card α := by rw [← List.toFinset_card_of_nodup hq.1,cover,Finset.card_univ]
  have hn : n = Fintype.card α - p.length := by omega
  exact ⟨q,hn ▸ tr,hq⟩

/-- A near-spanning simple path needs only rotations and the terminal addition
of its unique missing vertex. The square through that vertex supplies a cut. -/
theorem square_factor_one_hole (g : SquareSystem e) (v : α) (p : List α) (nd : p.Nodup)
    (legal : p.Chain' (fun u w => e u w = true)) (supp : ∀ w, w ∈ p ↔ w ≠ v) :
    ∃ q, Reach e p q ∧ (HamiltonOrdering e (v :: q) ∨ HamiltonOrdering e (q ++ [v])) := by
  have adj : e (g.H v) v = true := (g.adj_iff _ _).mpr (.inl (g.involH v).symm)
  obtain ⟨q,z,w,reach,endz,out,hzw⟩ := square_factor_extend g p nd legal
    ⟨g.H v,(supp _).mpr (g.h_ne _),v,fun h => (supp v).mp h rfl,adj⟩
  have wv : w = v := by by_contra h; exact out ((supp w).mpr h)
  subst w
  exact ⟨q,reach,complete_at_end g.sym ((reach_perm reach).nodup_iff.mpr nd) (reach_path g.sym legal reach)
    (fun u => (reach_perm reach).mem_iff.trans (supp u)) endz (g.sym _ _ hzw)⟩

/-- The rotation-extension theorem directly in terms of a connected cubic graph
and a partition into cyclically labelled four-cycles. -/
theorem cubic_square_factor_hamilton_trace {ι : Type} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (conn : G.Connected) (label : ι × Fin 4 ≃ α)
    (cubic : ∀ x, G.degree x = 3) (rim : ∀ i (j : Fin 4), G.Adj (label (i,j)) (label (i,j+1)))
    (p : List α) (nonempty : p ≠ []) (nd : p.Nodup) (legal : p.Chain' G.Adj) :
    ∃ q, ExtensionTrace (fun u v => decide (G.Adj u v)) p (Fintype.card α-p.length) q ∧
      HamiltonOrdering (fun u v => decide (G.Adj u v)) q :=
  square_factor_hamilton_trace G conn (.ofSquareFactor G label cubic rim) p nonempty nd
    (legal.imp (fun _ _ h => decide_eq_true h))

/-- Near-spanning paths in a cubic graph with a spanning square factor
complete by rotations followed by appending or prepending their missing vertex. -/
theorem cubic_square_factor_one_hole {ι : Type} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (label : ι × Fin 4 ≃ α) (cubic : ∀ x, G.degree x = 3)
    (rim : ∀ i (j : Fin 4), G.Adj (label (i,j)) (label (i,j+1)))
    (v : α) (p : List α) (nd : p.Nodup) (legal : p.Chain' G.Adj) (supp : ∀ w, w ∈ p ↔ w ≠ v) :
    ∃ q, Reach (fun u w => decide (G.Adj u w)) p q ∧
      (HamiltonOrdering (fun u w => decide (G.Adj u w)) (v :: q) ∨
       HamiltonOrdering (fun u w => decide (G.Adj u w)) (q ++ [v])) :=
  square_factor_one_hole (.ofSquareFactor G label cubic rim) v p nd
    (legal.imp (fun _ _ h => decide_eq_true h)) supp

private theorem realizes_chain (G : SimpleGraph α) (a : α) (t : List α)
    (chain : (a :: t).Chain' G.Adj) : ∃ b, ∃ w : G.Walk a b, w.support = a :: t := by
  induction t generalizing a with
  | nil => exact ⟨a,.nil,rfl⟩
  | cons c t ih =>
    obtain ⟨edge,chain'⟩ := List.chain'_cons.mp chain
    obtain ⟨b,w,hw⟩ := ih c chain'
    exact ⟨b,.cons edge w,by simp [hw]⟩

/-- For walks in the mathlib graph representation, the trace ends in an actual
Hamiltonian walk having exactly the support order returned by rotation-extension. -/
theorem square_factor_hamilton_walk [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (conn : G.Connected) (g : SquareSystem (fun u v => decide (G.Adj u v)))
    {a b : α} (p : G.Walk a b) (simple : p.IsPath) :
    ∃ u v, ∃ w : G.Walk u v,
      ExtensionTrace (fun u v => decide (G.Adj u v)) p.support (Fintype.card α-p.support.length) w.support ∧
      w.IsHamiltonian := by
  obtain ⟨q,tr,hq⟩ := square_factor_hamilton_trace G conn g p.support p.support_ne_nil simple.support_nodup
    (p.chain'_adj_support.imp (fun _ _ h => decide_eq_true h))
  cases q with
  | nil => simpa using hq.2.2 a
  | cons c t =>
    obtain ⟨v,w,hw⟩ := realizes_chain G c t (hq.2.1.imp (fun _ _ h => of_decide_eq_true h))
    refine ⟨c,v,w,hw.symm ▸ tr,?_⟩
    apply SimpleGraph.Walk.IsPath.isHamiltonian_of_mem
    · exact SimpleGraph.Walk.IsPath.mk' (hw.symm ▸ hq.1)
    · exact hw.symm ▸ hq.2.2

/-- Direct application to vertex-transitive cubic graphs with at least one
four-cycle and disjoint distinct four-cycle supports. -/
theorem disjoint_squares_hamilton_walk [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (conn : G.Connected) (cubic : ∀ x, G.degree x = 3)
    (transitive : ∀ x y, ∃ φ : G ≃g G, φ x = y) (square : ∃ s, IsSquareSupport G s)
    (disjoint : ∀ s t, IsSquareSupport G s → IsSquareSupport G t → ∀ x, x ∈ s → x ∈ t → s = t)
    {a b : α} (p : G.Walk a b) (simple : p.IsPath) : ∃ u v, ∃ w : G.Walk u v,
      ExtensionTrace (fun u v => decide (G.Adj u v)) p.support (Fintype.card α-p.support.length) w.support ∧
      w.IsHamiltonian :=
  square_factor_hamilton_walk G conn (.ofDisjointSquares G cubic transitive square disjoint) p simple

end CubicTrap.Alternating

#print axioms CubicTrap.Alternating.square_factor_one_hole
#print axioms CubicTrap.Alternating.square_factor_hamilton_trace

#print axioms CubicTrap.Alternating.cubic_square_factor_hamilton_trace
#print axioms CubicTrap.Alternating.cubic_square_factor_one_hole

#print axioms CubicTrap.Alternating.disjoint_squares_hamilton_walk
