import Directional
import ConsecutiveRepair
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor Isolated
variable {p : ℕ}

/-- A test entirely on the input list. From its fixed end the outside mate of b
immediately precedes b, and the moving tip is a rim neighbour of that mate. -/
def OrientedFarGate (r : ZMod p) (b : Vertex p) (P : List (Vertex p)) : Prop :=
  ∃ z l t, P.getLast?=some z ∧ P=l++mate r b::b::t ∧ (z=up (mate r b) ∨ z=down (mate r b))

def FarGate (r : ZMod p) (b : Vertex p) (P : List (Vertex p)) : Prop :=
  OrientedFarGate r b P ∨ OrientedFarGate r b P.reverse

private theorem gate_turn {r : ZMod p} {b : Vertex p} {P : List (Vertex p)}
    (nd : P.Nodup) (gate : OrientedFarGate r b P) :
    ∃ Q, Q∈rightMoves (adj r) P ∧ ¬Uses Q b (mate r b) ∧
      ∀v : Vertex p, ¬Uses P v (mate r v) → ¬Uses Q v (mate r v) := by
  obtain ⟨z,l,t,last,ord,rims⟩ := gate
  let d := mate r b
  have near : (graph r).Adj z d := ((moves r d z).mpr (.inr rims)).symm
  let Q := l++d::(b::t).reverse
  have pv : Pivot (adj r) P z d b Q := ⟨last,near,l,t,ord,rfl⟩
  have ne : z≠b := by
    have same : z.1=d.1 := by rcases rims with rfl|rfl <;> rfl
    intro eqv
    exact cross_ne r b.1 b.2 (same.symm.trans (congrArg Prod.fst eqv))
  exact ⟨Q,pv.move,fun used => Pivot.deletes_successor nd pv ne (uses_symm used),
    fun _ abs => pv.cutting_match_keeps_absent (m:=mate r) (frame r).invol ((frame r).invol b).symm ne abs⟩

/-- An oriented test at either endpoint implements an actual rotation and
cannot introduce a matching edge omitted by the input. -/
theorem far_gate_turn {r : ZMod p} {b : Vertex p} {P : List (Vertex p)}
    (nd : P.Nodup) (gate : FarGate r b P) :
    ∃ Q, Rotations (adj r) 1 P Q ∧ ¬Uses Q b (mate r b) ∧
      ∀v : Vertex p, ¬Uses P v (mate r v) → ¬Uses Q v (mate r v) := by
  rcases gate with right|left
  · obtain ⟨Q,step,gone,keep⟩ := gate_turn nd right
    exact ⟨Q,.right .start step,gone,keep⟩
  · obtain ⟨Q,step,gone,keep⟩ := gate_turn (List.nodup_reverse.mpr nd) left
    refine ⟨Q.reverse,.left .start step,by simpa only [Uses,reverse_edges] using gone,?_⟩
    intro v abs
    simpa only [Uses,reverse_edges] using keep v (by simpa only [Uses,reverse_edges] using abs)

private theorem far_after_turn (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {Q : List (Vertex p)} (nd : Q.Nodup) (lg : Q.Chain' (graph r).Adj)
    (sup : ∀v,v∈Q ↔ v≠h)
    (one : ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)))
    (two : ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g))) :
    ∃ n≤1,∃S, Rotations (adj r) n Q S ∧ IsEnd S (mate r h) := by
  apply two_far_edges_unused r h nd lg sup (i:=h.2-1) (by simp)
  intro t ht
  have labels : h.2-1+t=f ∨ h.2-1+t=g :=
    (show ∀ j f g t : Fin 5, FarPair j f g → (t=3 ∨ t=4) → j-1+t=f ∨ j-1+t=g by
      unfold FarPair; decide) _ _ _ _ far ht
  change ¬Uses Q ((mate r h).1,h.2-1+t) (mate r ((mate r h).1,h.2-1+t))
  rcases labels with eqv|eqv
  · rw [eqv]; exact one
  · rw [eqv]; exact two

/-- The test suffices even when other matching edges of the protected colour
are used. The first rotation drops the remaining far edge, the second (if
needed) exposes the hole's matching partner. -/
theorem far_gate_repair (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (gate : FarGate r (partnerPort r h g) P) :
    ∃Q, Rotations (adj r) 1 P Q ∧ ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g)) ∧
      ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      ∃ n≤1, ∃S, Rotations (adj r) n Q S ∧ IsEnd S (mate r h) := by
  obtain ⟨Q,turn,gone,keep⟩ := far_gate_turn nd gate
  have nof := keep _ shield
  have perm := reach_perm turn.reach
  exact ⟨Q,turn,gone,nof,far_after_turn r h far (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm lg turn.reach) (fun v => perm.mem_iff.trans (sup v)) nof gone⟩

/-- When the cut is the input's unique matching edge of colour g, the first
rotation leaves at most three matching colours. The same path admits the
one-further-rotation bound. -/
theorem far_gate_unique_three (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v))
    (unique : ∀v : Vertex p,v.2=g → Uses P v (mate r v) →
      s(v,mate r v)=s(partnerPort r h g,mate r (partnerPort r h g)))
    (gate : FarGate r (partnerPort r h g) P) :
    ∃Q, Rotations (adj r) 1 P Q ∧
      (∃S : Finset (Fin 5), S.card≤3 ∧ ∀v : Vertex p, Uses Q v (mate r v) → v.2∈S) ∧
      ∃ n≤1, ∃T, Rotations (adj r) n Q T ∧ IsEnd T (mate r h) := by
  classical
  obtain ⟨Q,turn,gone,keep⟩ := far_gate_turn nd gate
  have nof (v : Vertex p) (vf : v.2=f) := keep v (absent v vf)
  have nog (v : Vertex p) (vg : v.2=g) (had : Uses Q v (mate r v)) : False := by
    by_cases pre : Uses P v (mate r v)
    · have eqv := unique v vg pre
      exact gone (show s(partnerPort r h g,mate r (partnerPort r h g))∈edges Q by rw [←eqv]; exact had)
    · exact keep v pre had
  let S : Finset (Fin 5) := Finset.univ.filter (fun t => t≠f ∧ t≠g)
  have bound : S.card≤3 := (show ∀ j f g : Fin 5, FarPair j f g →
    (Finset.univ.filter (fun t => t≠f ∧ t≠g)).card≤3 by unfold FarPair; decide) _ _ _ far
  have perm := reach_perm turn.reach
  exact ⟨Q,turn,⟨S,bound,fun v had => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eqv => nof v eqv had,
    fun eqv => nog v eqv had⟩⟩,far_after_turn r h far (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm lg turn.reach) (fun v => perm.mem_iff.trans (sup v)) (nof _ rfl) gone⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.far_gate_repair
#print axioms CubicTrap.HaarPentagon.far_gate_unique_three
