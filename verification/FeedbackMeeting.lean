import SwitchArrival
namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
variable {α ι : Type} {e : α → α → Bool}

/-- Either end is in D, or both are in a common designated block c. -/
def gateOrMeeting (D : Set ι) (c i j : ι) : Prop := i∈D ∨ j∈D ∨ (i=c ∧ j=c)

private theorem no_cyclic_component {H : SimpleGraph ι} {S W : Set ι} (sub : S ⊆ W)
    (forest : (H.induce W).IsAcyclic) (j : ι) : ¬inCyclicComponent H S j := by
  rintro ⟨_,i,_,w,cy⟩
  let emb:=H.induceHomOfLE sub
  exact forest (w.map emb.toHom) (cy.map emb.injective)

/-- The residual graph may have any number of cycles through c. If every
remaining cycle uses c, two phases force a gate, a meeting at c, or growth. -/
theorem feedback_block_meeting [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) (D : Set ι) (c : ι) {P : List α} {u v : α}
    (hd : P.head?=some u) (tl : P.getLast?=some v) (nd : P.Nodup) (leg : EdgeChain e P)
    (long : 2≤P.length) (safe : ¬Uses P f (g.mate f))
    (forest : (g.quotientGraph.induce {z | z∉D ∧ z≠c}).IsAcyclic) :
    phaseArrival g f (gateOrMeeting D c) 2 P := by
  classical
  let T := gateOrMeeting D c
  let H := g.quotientGraph
  let K : Set ι := Set.univ
  have dead (b : ι) : ¬survivesPhases H K T 1 c b := by
    intro live
    apply no_cyclic_component (W:={z | z∉D ∧ z≠c}) (j:=b) _ forest live.2
    intro z hz
    exact ⟨fun d => hz.2 (.inl d),fun eqv => hz.2 (.inr (.inr ⟨eqv,rfl⟩))⟩
  apply alternating_arrival g simple f K T 2 hd tl nd leg long safe (fun _ _ => Set.mem_univ _)
  intro live
  apply no_cyclic_component (W:={z | z∉D ∧ z≠c}) (j:=g.block v) _ forest live.2
  intro z hz
  exact ⟨fun d => hz.2.1 (.inl d),fun eqv => dead _ (eqv ▸ hz.2)⟩

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.feedback_block_meeting
