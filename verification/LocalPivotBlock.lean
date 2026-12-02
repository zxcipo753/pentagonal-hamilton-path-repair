import GateEquivalence
import FarBlockEnd
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor
variable {p : ℕ}

private theorem inner_pivot_ends_aux (r : ZMod p) (h : Vertex p) {f g : Fin 5}
    {P Q : List (Vertex p)} {z : Vertex p} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (pv : Pivot (adj r) P z (partnerPort r h g) (mate r (partnerPort r h g)) Q)
    (ne : z≠mate r (partnerPort r h g))
    (read : Q.Nodup → Q.Chain' (graph r).Adj → (∀v,v∈Q ↔ v≠h) →
      ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)) →
      ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g)) →
      ∃w, IsEnd Q w ∧ w.1=(mate r h).1) :
    ∀v : Vertex p, IsEnd P v → v.1=(mate r h).1 := by
  let b := partnerPort r h g
  let d := mate r b
  have run : Reach (adj r) P Q := .right .start pv.move
  have perm := reach_perm run
  have absent := pv.cutting_match_keeps_absent (m:=mate r) (frame r).invol rfl ne shield
  obtain ⟨w,ends,inside⟩ := read (perm.nodup_iff.mpr nd) (reach_path (frame r).symm lg run)
    (fun v => perm.mem_iff.trans (sup v)) absent (Pivot.deletes_successor nd pv ne)
  have zBlock : z.1=b.1 := by
    have rims := ((moves r b z).mp ((frame r).symm _ _ pv.2.1)).resolve_left ne
    rcases rims with rfl|rfl <;> rfl
  have head : P.head?=some w := by
    rcases ends with first|last
    · exact (right_change pv.move).1.trans first
    · have eqv : d=w := Option.some.inj (pv.last.symm.trans last)
      exact (cross_ne r b.1 b.2 ((congrArg Prod.fst eqv).trans inside)).elim
  intro v endpoint
  rcases endpoint with first|last
  · exact (congrArg Prod.fst (Option.some.inj (first.symm.trans head))).trans inside
  · exact (congrArg Prod.fst (Option.some.inj (last.symm.trans pv.1))).trans zBlock

/-- With only the local shield in force, an inner-pivot deletion can occur
only if both ends of the input lie in the partner pentagon. -/
theorem inner_pivot_both_ends (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P Q : List (Vertex p)} {z : Vertex p} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (pv : Pivot (adj r) P z (partnerPort r h g) (mate r (partnerPort r h g)) Q)
    (ne : z≠mate r (partnerPort r h g)) :
    ∀v : Vertex p, IsEnd P v → v.1=(mate r h).1 :=
  inner_pivot_ends_aux r h nd lg sup shield pv ne (far_block_end r h far)

open private right_of_pivot from GateEquivalence

private theorem one_outside (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g)))
    (outside : ∃ v, IsEnd P v ∧ v.1≠(mate r h).1)
    (drop : RightDrop r (partnerPort r h g) P) : OrientedFarGate r (partnerPort r h g) P := by
  obtain ⟨v,endpoint,away⟩ := outside
  obtain ⟨Q,mv,gone⟩ := drop
  rcases (right_deletes_iff nd used).mp ⟨mv,gone⟩ with ⟨z,pv,proper⟩|⟨z,pv,proper⟩
  · exact (away (inner_pivot_both_ends r h far nd lg sup shield pv proper v endpoint)).elim
  · exact right_of_pivot pv proper

/-- An endpoint outside the partner pentagon rules out the inner pivot
without any global palette restriction. The outside two-port test is then
necessary and sufficient for either choice of fixed end. -/
theorem outside_end_drop_iff (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g)))
    (outside : ∃ v, IsEnd P v ∧ v.1≠(mate r h).1) :
    CanDrop r (partnerPort r h g) P ↔ FarGate r (partnerPort r h g) P := by
  constructor
  · rintro (drop|drop)
    · exact .inl (one_outside r h far nd lg sup shield used outside drop)
    · have lg' : P.reverse.Chain' (graph r).Adj := List.chain'_reverse.mpr (lg.imp fun _ _ ed => ed.symm)
      obtain ⟨v,endpoint,away⟩ := outside
      exact .inr (one_outside r h far (List.nodup_reverse.mpr nd) lg' (fun x => List.mem_reverse.trans (sup x))
        (by simpa only [Uses,reverse_edges] using shield) (by simpa only [Uses,reverse_edges] using used)
        ⟨v,by simpa only [IsEnd,List.head?_reverse,List.getLast?_reverse,or_comm] using endpoint,away⟩ drop)
  · intro gate
    exact (unrestricted_drop_iff nd used).mpr (.inl gate)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.inner_pivot_both_ends
#print axioms CubicTrap.HaarPentagon.outside_end_drop_iff
