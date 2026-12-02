import ConsecutiveRepair
import IsolatedRepair

namespace CubicTrap.HaarPentagon
open Posa PosaExchange Alternating SharpRepair PentagonFactor HoleSubdivision HoleSubdivision.HoleGraph
variable {p : ℕ} [Fact p.Prime]

/-- Any palette of at most three initial matching colours is repairable in
one preliminary rotation and one two-edge exchange, with no subsequent rotation. -/
theorem three_colour_bounded (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (S : Finset (Fin 5)) (small : S.card≤3)
    (within : ∀v, Uses P v (mate r v) → v.2∈S) :
    ∃ n≤1, ∃ Q s, Rotations (adj r) n P Q ∧ Q.Perm s ∧ AtMost 2 Q s ∧
      s.Chain' (graph r).Adj ∧ ∃z, IsEnd s z ∧ (graph r).Adj z h := by
  have classify : ∀ T : Finset (Fin 5), T.card≤3 →
      (∃i : Fin 5,T⊆{i,i+1,i+2}) ∨ (∃i : Fin 5,T⊆{i,i+1,i+3}) := by decide
  rcases classify S small with ⟨i,sub⟩|⟨i,sub⟩
  · have pal : ConsecutiveUsed r P i := by
      intro v used
      simpa only [Finset.mem_insert,Finset.mem_singleton] using sub (within v used)
    obtain ⟨n,nb,Q,z,steps,tip,touch⟩ := consecutive_one r h nd leg sup pal
    have same : AtMost 2 Q Q := ⟨edges Q,0,0,by simp,by simp,by simp,by simp⟩
    exact ⟨n,nb,Q,Q,steps,.refl _,same,reach_path (frame r).symm leg steps.reach,z,tip,touch⟩
  · apply Isolated.isolated_repair_bounded r ord h nd leg sup (i:=i)
    intro v used
    simpa only [Finset.mem_insert,Finset.mem_singleton] using sub (within v used)

omit [Fact p.Prime] in
private theorem edge_graph (r : ZMod p) : edge (graph r)=adj r := by
  funext a b
  by_cases yes : (graph r).Adj a b
  · simp [edge,yes,show adj r a b=true from yes]
  · simp [edge,yes,show adj r a b=false from Bool.eq_false_iff.mpr yes]

theorem three_colour_full (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (S : Finset (Fin 5)) (small : S.card≤3)
    (within : ∀v, Uses P v (mate r v) → v.2∈S) :
    ExchangeRepair (graph r) h 2 P := by
  obtain ⟨_,_,Q,s,steps,perm,budget,chain,z,tip,touch⟩ := three_colour_bounded r ord h nd leg sup S small within
  have same := perm.symm.trans (reach_perm steps.reach)
  refine ⟨Q,s,(edge_graph r).symm ▸ steps.reach,perm,budget,chain,?_⟩
  apply exposure_hamilton (graph r) h (e:=adj r) (fun _ _ => Iff.rfl)
    (same.nodup_iff.mpr nd) chain (fun v => same.mem_iff.trans (sup v))
  exact ⟨s,z,.start,tip,touch⟩

/-- A full-rule failure cannot even reach a three-colour ordering by
rotations before the exchange. -/
theorem four_colours_necessary (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P Q : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (fail : ¬ExchangeRepair (graph r) h 2 P)
    (access : Reach (adj r) P Q) (S : Finset (Fin 5))
    (within : ∀v, Uses Q v (mate r v) → v.2∈S) : 4≤S.card := by
  by_contra! small
  have perm := reach_perm access
  obtain ⟨a,b,steps,sh,budget,legal,repair⟩ := three_colour_full r ord h (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm leg access) (fun v => perm.mem_iff.trans (sup v)) S (by omega) within
  exact fail ⟨a,b,tailReach ((edge_graph r).symm ▸ access) steps,sh,budget,legal,repair⟩

theorem three_colour_marked (r : ZMod p) (ord : orderOf r=5) (h : Vertex p)
    {P : List (Vertex p)} (nd : P.Nodup) (leg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (S : Finset (Fin 5)) (small : S.card≤3)
    (within : ∀v, Uses P v (mate r v) → v.2∈S)
    {x z : Vertex p} (fx : P.head?=some x) (lz : P.getLast?=some z)
    (away : ¬(graph r).Adj h x) (far : ¬(graph r).Adj h z) :
    SealedTest (core (graph r) h) (mark (graph r) h) 2 (suppressedOrder (graph r) h P) :=
  (original_protocol_iff_sealed (graph r) h (cubic r) (egirth_five r ord).ge nd leg sup fx lz away far).mp
    (three_colour_full r ord h nd leg sup S small within)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.three_colour_bounded
#print axioms CubicTrap.HaarPentagon.four_colours_necessary
#print axioms CubicTrap.HaarPentagon.three_colour_marked
