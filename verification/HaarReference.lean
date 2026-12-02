import HaarDistance
import HaarHost
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace CubicTrap.HaarPentagon
open PentagonFactor SimpleGraph
variable {p : ℕ}

def RetainedRim (i a b : Fin 5) : Prop :=
  (b=a+1 ∨ a=b+1) ∧ ¬((a=i ∧ b=i+1) ∨ (a=i+1 ∧ b=i))

instance (i a b : Fin 5) : Decidable (RetainedRim i a b) := by unfold RetainedRim; infer_instance

def ReferenceEdge (r : ZMod p) (i : Fin 5) (x y : Vertex p) : Prop :=
  (y=mate r x ∧ (x.2=i ∨ x.2=i+1)) ∨ (x.1=y.1 ∧ RetainedRim i x.2 y.2)

def reference (r : ZMod p) (i : Fin 5) : SimpleGraph (Vertex p) where
  Adj := ReferenceEdge r i
  symm := by
    intro x y h
    rcases h with ⟨rfl,ok⟩|⟨eqv,hh⟩
    · exact .inl ⟨((frame r).invol x).symm,ok⟩
    · exact .inr ⟨eqv.symm,(show ∀i a b : Fin 5, RetainedRim i a b → RetainedRim i b a by decide) _ _ _ hh⟩
  loopless := by
    intro x h
    rcases h with ⟨eqv,_⟩|⟨_,hh⟩
    · exact (cross_ne r x.1 x.2) (congrArg Prod.fst eqv.symm)
    · exact (show ∀i a : Fin 5, ¬RetainedRim i a a by decide) _ _ hh

theorem reference_sub (r : ZMod p) (i : Fin 5) : reference r i ≤ graph r := by
  rintro x y (⟨m,_⟩|⟨s,h,_⟩)
  · exact (graph_adj ..).mpr (.inl m)
  · exact (graph_adj ..).mpr (.inr ⟨s,h⟩)

private theorem reach_rim (r : ZMod p) (i : Fin 5) (b : Block p) (s t : Fin 5) :
    (reference r i).Reachable (b,s) (b,t) := by
  let R := reference r i
  have walk (k : Fin 5) : R.Reachable (b,i+1) (b,i+k) := by
    have step {a c : Fin 5} (h : RetainedRim i (i+a) (i+c)) : R.Reachable (b,i+a) (b,i+c) :=
      SimpleGraph.Adj.reachable (G:=R) (.inr ⟨rfl,h⟩)
    have ok : ∀i : Fin 5, RetainedRim i (i+1) (i+2) ∧ RetainedRim i (i+2) (i+3) ∧
      RetainedRim i (i+3) (i+4) ∧ RetainedRim i (i+4) (i+0) := by decide
    have w₂ := step (ok i).1
    have w₃ := w₂.trans (step (ok i).2.1)
    have w₄ := w₃.trans (step (ok i).2.2.1)
    fin_cases k
    · exact w₄.trans (step (ok i).2.2.2)
    · exact .rfl
    · exact w₂
    · exact w₃
    · exact w₄
  have all (j : Fin 5) : R.Reachable (b,i+1) (b,j) := by
    simpa only [add_sub_cancel_left, add_sub_cancel] using walk (j-i)
  exact (all s).symm.trans (all t)

theorem reference_connected [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) :
    (reference r i).Connected := by
  constructor
  rintro ⟨s,a⟩ ⟨t,b⟩
  obtain ⟨n,_,route⟩ := two_port_distance r ord ((show ∀i : Fin 5,i≠i+1 by decide) i) s t
  have bridge (u : Block p) {k : Fin 5} (hk : k=i ∨ k=i+1) :
      (reference r i).Reachable (u,i) ((frame r).colourStep u k,i) := by
    exact (reach_rim r i u i k).trans ((SimpleGraph.Adj.reachable (G:=reference r i)
      (show ReferenceEdge r i (u,k) (mate r (u,k)) from .inl ⟨rfl,hk⟩)).trans
      (reach_rim r i _ k i))
  have lifts {k u} (w : ColourWalk (frame r) i (i+1) s k u) : (reference r i).Reachable (s,i) (u,i) := by
    induction w with
    | nil => exact .rfl
    | left _ ih => exact ih.trans (bridge _ (.inl rfl))
    | right _ ih => exact ih.trans (bridge _ (.inr rfl))
  exact (reach_rim r i s a i).trans ((lifts route).trans (reach_rim r i t i b))

private theorem reference_neighbors (r : ZMod p) (i : Fin 5) (x : Vertex p) :
    ∃ a b : Vertex p, a≠b ∧ (reference r i).neighborSet x={a,b} := by
  rcases x with ⟨t,k⟩
  by_cases active : k=i ∨ k=i+1
  · obtain ⟨c,hc⟩ := (show ∀i k : Fin 5, k=i ∨ k=i+1 → ∃ c, ∀l, RetainedRim i k l ↔ l=c by decide) i k active
    refine ⟨mate r (t,k),(t,c),fun eqv => (cross_ne r t k) (congrArg Prod.fst eqv),?_⟩
    ext y
    rcases y with ⟨b,l⟩
    change (_ ∨ t=b ∧ RetainedRim i k l) ↔ _ ∨ _
    simp only [hc,active,and_true,Set.mem_singleton_iff,Prod.mk.injEq,eq_comm (a:=t) (b:=b)]
  · obtain ⟨c,d,cd,hh⟩ := (show ∀i k : Fin 5, ¬(k=i ∨ k=i+1) → ∃ c d, c≠d ∧
      ∀l, RetainedRim i k l ↔ (l=c ∨ l=d) by decide) i k active
    refine ⟨(t,c),(t,d),fun eqv => cd (congrArg Prod.snd eqv),?_⟩
    ext y
    rcases y with ⟨b,l⟩
    change (_ ∨ t=b ∧ RetainedRim i k l) ↔ _ ∨ _
    simp only [hh,active,and_false,false_or,Set.mem_singleton_iff,Prod.mk.injEq,eq_comm (a:=t) (b:=b),and_or_left]

theorem reference_cycle [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) (h : Vertex p) :
    ∃ w : (reference r i).Walk h h, w.IsCycle ∧ (∀ v, v∈w.support) ∧
      ∀ x y, s(x,y)∈w.edges ↔ ReferenceEdge r i x y := by
  classical
  let R := reference r i
  have degree (x : Vertex p) : (R.neighborSet x).ncard=2 := by
    obtain ⟨a,b,ne,eqv⟩ := reference_neighbors r i x
    rw [eqv,Set.ncard_pair ne]
  have full (x : Vertex p) : x∈(R.connectedComponentMk h).supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff ..).mpr <| SimpleGraph.ConnectedComponent.eq.mpr ((reference_connected r ord i).preconnected ..)
  obtain ⟨w,cycle,verts⟩ := SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (G:=R) (fun {x} _ => degree x) (full h) (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have seen (x) : x∈w.support := w.mem_verts_toSubgraph.mp (verts.symm ▸ full x)
  refine ⟨w,cycle,seen,?_⟩
  intro x y
  have setEq : w.toSubgraph.neighborSet x=R.neighborSet x := Set.eq_of_subset_of_ncard_le
    (w.toSubgraph.neighborSet_subset x) (by rw [degree,cycle.ncard_neighborSet_toSubgraph_eq_two (seen x)])
  have ee : y∈w.toSubgraph.neighborSet x ↔ y∈R.neighborSet x := setEq ▸ Iff.rfl
  exact w.mem_edges_toSubgraph.symm.trans ee
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.reference_cycle
