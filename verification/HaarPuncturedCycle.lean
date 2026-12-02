import HaarReference
import PunctureReference

namespace CubicTrap.HaarPentagon
open Alternating

/-- Removing the hole from the reference Hamilton cycle gives an exposed
ordering. Its edges are precisely the retained edges with both vertices present. -/
theorem punctured_reference [Fact p.Prime] (r : ZMod p) (ord : orderOf r=5) (i : Fin 5) (h : Vertex p) :
    ∃ s : List (Vertex p), s.Nodup ∧ (∀ v,v∈s ↔ v≠h) ∧ s.Chain' (graph r).Adj ∧
      (∀ x y,Uses s x y ↔ ReferenceEdge r i x y ∧ x≠h ∧ y≠h) ∧
      ∃ z,s.head?=some z ∧ (graph r).Adj h z := by
  obtain ⟨walk,cycle,span,edges⟩ := reference_cycle r ord i h
  obtain ⟨s,nd,sup,chain,used,z,endpt,touch⟩ := puncture_spanning_cycle walk cycle span edges
  exact ⟨s,nd,sup,chain.imp (fun _ _ ed => reference_sub r i ed),used,z,endpt,reference_sub r i touch⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.punctured_reference
