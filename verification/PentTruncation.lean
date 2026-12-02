import PentCore

namespace CubicTrap.PentagonFactor
open scoped Classical
variable {ι : Type}

/-- A cyclic order on the five edges incident to each quotient vertex. -/
abbrev Ports (Q : SimpleGraph ι) := ∀ i, Fin 5 ≃ Q.neighborSet i

namespace Ports
variable {Q : SimpleGraph ι} (order : Ports Q)

private def dartEquiv : (ι × Fin 5) ≃ Q.Dart where
  toFun x := ⟨(x.1,(order x.1 x.2).val),(order x.1 x.2).property⟩
  invFun d := (d.fst,(order d.fst).symm ⟨d.snd,d.adj⟩)
  left_inv := by
    rintro ⟨i,j⟩
    exact congrArg (Prod.mk i) ((order i).symm_apply_apply j)
  right_inv := by
    intro d
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg Subtype.val ((order d.fst).apply_symm_apply ⟨d.snd,d.adj⟩)))

/-- The vertex matched across the quotient edge represented by a port. -/
def mate (x : ι × Fin 5) : ι × Fin 5 :=
  (dartEquiv order).symm ((dartEquiv order x).symm)

theorem mate_invol : Function.Involutive (mate order) := by
  intro x
  simp [mate]

/-- Adjacency of the ordinary truncation, including matching edges and
cyclically consecutive ports at the same quotient vertex. -/
noncomputable def adjacent (x y : ι × Fin 5) : Bool :=
  decide (y=mate order x ∨ x.1=y.1 ∧ (y.2=x.2+1 ∨ x.2=y.2+1))

noncomputable def frame : Frame (ι × Fin 5) ι (adjacent order) where
  coord := Equiv.refl _
  mate := mate order
  invol := mate_invol order
  outside x := (order x.1 x.2).property.ne.symm
  adj _ _ := decide_eq_true_iff

theorem simple_ports : (frame order).simplePorts := by
  rintro ⟨i,j⟩ ⟨k,t⟩ same dest
  change i=k at same
  subst k
  have jj : j=t := (order i).injective (Subtype.ext dest)
  exact congrArg (Prod.mk i) jj

theorem quotient_eq : (frame order).quotientGraph = Q := by
  ext i k
  constructor
  · rintro ⟨⟨a,j⟩,rfl,rfl⟩
    exact (order a j).property
  · intro edge
    let t : Q.neighborSet i := ⟨k,edge⟩
    refine ⟨(i,(order i).symm t),rfl,?_⟩
    change ((order i) ((order i).symm t)).val = k
    simp [t]

/-- A prescribed path in the truncation either extends under fixed-root
rotations or its attainable endpoint blocks contain a cycle in Q itself. -/
theorem extend_or_cycle [Finite ι] (p : List (ι × Fin 5)) (nd : p.Nodup)
    (legal : p.Chain' (fun x y => adjacent order x y = true)) (size : 2 ≤ p.length) :
    CanGrowRight (adjacent order) p ∨
      ((∃ i, ∃ w : (Q.induce ((frame order).tipBlocks p)).Walk i i, w.IsCycle) ∧
        Q.girth ≤ Nat.card ((frame order).tipBlocks p)) := by
  let property (G : SimpleGraph ι) : Prop := CanGrowRight (adjacent order) p ∨
    ((∃ i, ∃ w : (G.induce ((frame order).tipBlocks p)).Walk i i, w.IsCycle) ∧
      G.girth ≤ Nat.card ((frame order).tipBlocks p))
  exact Eq.mp (congrArg property (quotient_eq order))
    (extend_or_quotient_cycle (frame order) (simple_ports order) nd legal size)

end Ports
end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.Ports.simple_ports
#print axioms CubicTrap.PentagonFactor.Ports.quotient_eq
#print axioms CubicTrap.PentagonFactor.Ports.extend_or_cycle
