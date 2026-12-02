import ShieldUsableCycle

namespace CubicTrap.PentagonFactor
open Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentEscape.listing from PentEscapeFrame
open private rim_blocks from PentFourLocal
open private protected_right from GuardedProduct
variable {α ι : Type} {e : α → α → Bool}

/-- From a moving tip with no attainable contact to the exterior, both rim
neighbours and the tip itself belong to the arm, even in the root block. -/
private theorem rim_three (g : Frame α ι e) {f : α} {A : List α} {b : ι}
    (stuck : ¬UsableGrowth g f A) (hit : b∈shieldBlocks g f A) :
    ∃ F : Fin 3 ↪ α, ∀ i, F i∈A ∧ g.block (F i)=b := by
  obtain ⟨Q,z,reach,last,eqv⟩ := hit
  let C := frameRim g z
  have base : C.f 0=z := by simp [C,frameRim,CubicTrap.PentEscape.listing]
  have row (j : Fin 5) : g.block (C.f j)=b :=
    (rim_blocks g C j).trans ((congrArg g.block base).trans eqv)
  have mem (j : Fin 5) (adj : e (C.f 0) (C.f j)=true) : C.f j∈A := by
    by_contra no
    exact stuck ⟨Q,z,C.f j,reach,last,no,base ▸ adj, same_block_unmarked g (eqv.trans (row j).symm)⟩
  let t : Fin 3 → Fin 5 := ![0,1,4]
  have inj : Function.Injective t := by decide
  refine ⟨⟨fun j => C.f (t j),C.f.injective.comp inj⟩,fun i => ⟨?_,row _⟩⟩
  fin_cases i
  · exact base ▸ (reach_perm reach.ordinary.reach).mem_iff.mp (List.mem_of_getLast? last)
  · exact mem 1 ((C.adj ..).mpr (.inr (.inl rfl)))
  · exact mem 4 ((C.adj ..).mpr (.inl rfl))

/-- Disjoint paths that cannot reach an exterior neighbour while protecting
the same matching edge have disjoint attainable endpoint blocks. -/
theorem shield_blocks_disjoint (g : Frame α ι e) {f : α} {L R : List α}
    (cut : ∀ {x}, x∈L → x∈R → False)
    (left : ¬UsableGrowth g f L) (right : ¬UsableGrowth g f R) :
    Disjoint (shieldBlocks g f L) (shieldBlocks g f R) := by
  apply Set.disjoint_left.mpr
  intro b bl br
  obtain ⟨u,hu⟩ := rim_three g left bl
  obtain ⟨v,hv⟩ := rim_three g right br
  let both : Fin 3 ⊕ Fin 3 → α := Sum.elim u v
  have same (i) : g.block (both i)=b := by cases i with
    | inl j => exact (hu j).2
    | inr j => exact (hv j).2
  have inj : Function.Injective both := by
    rintro (i|i) (j|j) eqv
    · exact congrArg Sum.inl (u.injective eqv)
    · change u i=v j at eqv
      exact (cut (hu i).1 (eqv ▸ (hv j).1)).elim
    · change v i=u j at eqv
      exact (cut (hu j).1 (eqv.symm ▸ (hv i).1)).elim
    · exact congrArg Sum.inr (v.injective eqv)
  have portInj : Function.Injective (fun i => (g.coord (both i)).2) :=
    fun i j samePort => inj (g.coord.injective (Prod.ext ((same i).trans (same j).symm) samePort))
  have bound := Fintype.card_le_of_injective _ portInj
  simp at bound

/-- Two vertex-disjoint cycles occur in the indicated quotient region.
The containing vertex sets may be larger than the supports of the cycles. -/
def HasCyclePair (G : SimpleGraph ι) (region : Set ι) : Prop :=
  ∃ S T : Set ι, S ⊆ region ∧ T ⊆ region ∧ Disjoint S T ∧
    (∃ i, ∃ w : (G.induce S).Walk i i,w.IsCycle) ∧
    (∃ j, ∃ v : (G.induce T).Walk j j,v.IsCycle)

/-- What a rooted arm can force before the first contact across its cut. -/
def ArmArrival (g : Frame α ι e) (f : α) (L : List α) (D : Set ι) : Prop :=
  UsableGrowth g f L ∨ ∃b∈shieldBlocks g f L,b∈D

/-- A cycle-packing obstruction to avoiding the target with both ends.
The eligible region is computed from the two input arms and their roots. -/
theorem protected_two_arm_arrival [Finite ι] (g : Frame α ι e) (simple : g.simplePorts)
    (f : α) {L R : List α} {l r : α} (D : Set ι)
    (lh : L.head?=some l) (rh : R.head?=some r) (cut : ∀ {x},x∈L → x∈R → False)
    (ln : L.Nodup) (rn : R.Nodup) (ll : EdgeChain e L) (rl : EdgeChain e R)
    (ld : 2≤L.length) (rd : 2≤R.length) (ls : ¬Uses L f (g.mate f)) (rs : ¬Uses R f (g.mate f))
    (one : ¬HasCyclePair g.quotientGraph (denseComplement g L l D ∪ denseComplement g R r D)) :
    ArmArrival g f L D ∨ ArmArrival g f R D := by
  classical
  by_contra! no
  have left := fun h => no.1 (show ArmArrival g f L D from .inl h)
  have right := fun h => no.2 (show ArmArrival g f R D from .inl h)
  have subset {P : List α} {u : α} (head : P.head?=some u) (nd : P.Nodup) (leg : EdgeChain e P)
      (absent : ¬ArmArrival g f P D) : shieldBlocks g f P ⊆ denseComplement g P u D := by
    intro b access
    exact ⟨or_iff_not_imp_left.mpr (fun diff => usable_four_in_trapped_block g head nd leg
      (fun growth => absent (.inl growth)) access diff), fun mem => absent (.inr ⟨b,access,mem⟩)⟩
  apply one
  exact ⟨_,_,(subset lh ln ll no.1).trans Set.subset_union_left,
    (subset rh rn rl no.2).trans Set.subset_union_right,shield_blocks_disjoint g cut left right,
    (usable_or_quotient_cycle g simple f ln ll ld ls).resolve_left left,
    (usable_or_quotient_cycle g simple f rn rl rd rs).resolve_left right⟩

theorem ShieldRoot.deleted [DecidableEq α] {g : Frame α ι e} {f : α} {P Q : List α}
    (r : ShieldRoot g f P Q) : Rooted (withoutEdge e f (g.mate f)) P Q := by
  induction r with
  | refl => exact .refl
  | tail _ step ih =>
    rcases protected_right step.1 step.2 with eqv|cut
    · exact eqv ▸ ih
    · exact ih.tail cut

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.protected_two_arm_arrival
