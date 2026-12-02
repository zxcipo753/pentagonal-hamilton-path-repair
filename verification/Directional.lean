import Charge
import DeletionGate
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves
variable {p : ℕ}

/-- The port of colour g in the block of the matching partner of h. -/
abbrev partnerPort (r : ZMod p) (h : Vertex p) (g : Fin 5) : Vertex p := ((mate r h).1,g)

/-- The two assignments of the missing colour f and the surviving far colour g. -/
def FarPair (j f g : Fin 5) : Prop :=
  (f=j+2 ∧ g=j-2) ∨ (f=j-2 ∧ g=j+2)

private theorem far_table : ∀ (s : Bool) (j f g : Fin 5), FarPair j f g →
    j≠f ∧ g≠f ∧ Bool.xor s (((g-(f+1)).val%2)==1)=Bool.xor s (((j-(f+1)).val%2)==1) := by
  unfold FarPair
  decide

private theorem same_far_class (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g) :
    sideBit f (mate r (partnerPort r h g))=sideBit f h := by
  simpa only [sideBit,partnerPort,mate,cross,Bool.not_not] using (far_table h.1.1 _ _ _ far).2.2

/-- On the first rotation dropping the remaining far matching edge, the pivot
must be its end outside the hole partner's block. The old tip is a rim neighbour
of that pivot and the new tip lies inside the partner block. -/
theorem right_far_deletion_iff (r : ZMod p) (h : Vertex p) (f g : Fin 5) (far : FarPair h.2 f g)
    {P Q : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    (Q∈rightMoves (adj r) P ∧ ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g))) ↔
      ∃ z, Pivot (adj r) P z (mate r (partnerPort r h g)) (partnerPort r h g) Q ∧
        (z=up (mate r (partnerPort r h g)) ∨ z=down (mate r (partnerPort r h g))) := by
  let b := partnerPort r h g
  let d := mate r b
  change Uses P b d at used
  change (_ ∧ ¬Uses Q b d) ↔ ∃ z, Pivot _ P z d b Q ∧ (z=up d ∨ z=down d)
  have mb : mate r d=b := (frame r).invol b
  have sep := far_table h.1.1 _ _ _ far
  rw [right_deletes_iff nd used]
  constructor
  · rintro (⟨z,piv,proper⟩|⟨z,piv,proper⟩)
    · have run : Reach (adj r) P Q := .right .start piv.move
      have perm := reach_perm run
      have abq (v : Vertex p) (vf : v.2=f) : ¬Uses Q v (mate r v) :=
        piv.cutting_match_keeps_absent (m:=mate r) (frame r).invol rfl proper (absent v vf)
      have hit : IsEnd (dropF f Q) d := retained_tip (.inr piv.last) (show d.2≠f from sep.2.1)
      exact (projected_end_class r f h (perm.nodup_iff.mpr nd) (reach_path (frame r).symm lg run)
        (fun v => perm.mem_iff.trans (sup v)) abq sep.1 hit (same_far_class r h far)).elim
    · have edges := (moves r d z).mp ((frame r).symm _ _ piv.2.1)
      exact ⟨z,piv,edges.resolve_left (fun same => proper (same.trans mb))⟩
  · rintro ⟨z,piv,rims⟩
    refine .inr ⟨z,piv,?_⟩
    intro same
    have outside := cross_ne r b.1 b.2
    have blocks : z.1=d.1 := by rcases rims with rfl|rfl <;> rfl
    exact outside (blocks.symm.trans (congrArg Prod.fst same))

theorem left_far_deletion_iff (r : ZMod p) (h : Vertex p) (f g : Fin 5) (far : FarPair h.2 f g)
    {P Q : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    (Q.reverse∈rightMoves (adj r) P.reverse ∧ ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g))) ↔
      ∃ z, Pivot (adj r) P.reverse z (mate r (partnerPort r h g)) (partnerPort r h g) Q.reverse ∧
        (z=up (mate r (partnerPort r h g)) ∨ z=down (mate r (partnerPort r h g))) := by
  have revleg : P.reverse.Chain' (graph r).Adj := List.chain'_reverse.mpr (lg.imp fun _ _ ed => ed.symm)
  simpa only [Uses,reverse_edges] using (right_far_deletion_iff r h f g far (P:=P.reverse) (Q:=Q.reverse)
    (List.nodup_reverse.mpr nd) revleg (fun v => (List.mem_reverse).trans (sup v))
    (fun v vf => by simpa only [Uses,reverse_edges] using absent v vf)
    (by simpa only [Uses,reverse_edges] using used))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.right_far_deletion_iff
#print axioms CubicTrap.HaarPentagon.left_far_deletion_iff
