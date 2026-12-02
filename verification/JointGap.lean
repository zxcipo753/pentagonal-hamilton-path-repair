import OutsideTurn
import MateForms

namespace CubicTrap.PentagonFactor
open Posa PosaExchange SharpRepair Alternating PentEscape

variable {α ι : Type} {e : α → α → Bool}

/-- Exact local traces in the punctured block and the opposite block. -/
def ThroughHole (g : Frame α ι e) (A : Rim e g.mate) (P : List α) : Prop :=
  (∀ t, ¬IsEnd P (A.f t)) ∧
  (∀t : Fin 5,Uses P (A.f t) (A.f (t+1)) ↔ t=2 ∨ t=3 ∨ t=4) ∧
  (∀t : Fin 5,Uses P (A.f t) (g.mate (A.f t)) ↔ t=0 ∨ t=2)

def ThroughMate (g : Frame α ι e) (B : Rim e g.mate) (P : List α) : Prop :=
  (∀ t, ¬IsEnd P (B.f t)) ∧ MateForms.Pattern g B P 27 false true

/-- Normalizing the punctured block preserves the canonical through-arc in an
already normalized mate block. All unused matching edges remain unused. -/
theorem joint_gap_finish (g : Frame α ι e) (A B : Rim e g.mate) {P : List α}
    (nd : P.Nodup) (lg : P.Chain' (fun x y => e x y=true))
    (present : ∀t : Fin 5,t≠1 → A.f t∈P) (hole : A.f 1∉P)
    (off : ¬Uses P (A.f 4) (g.mate (A.f 4))) (base : ThroughMate g B P)
    (disjoint : ∀i j,B.f i≠A.f j) (distant : ∀i,B.f i≠g.mate (A.f 3)) :
    ∃ n≤1, ∃Q, Rotations e n P Q ∧ ThroughMate g B Q ∧
      (∀v,Uses Q v (g.mate v) → Uses P v (g.mate v)) ∧
      (IsEnd Q (A.f 0) ∨ IsEnd Q (A.f 2) ∨ ThroughHole g A Q) := by
  classical
  have stay (ok : IsEnd P (A.f 0) ∨ IsEnd P (A.f 2) ∨ ThroughHole g A P) :
      ∃ n≤1, ∃Q, Rotations e n P Q ∧ ThroughMate g B Q ∧
        (∀v,Uses Q v (g.mate v) → Uses P v (g.mate v)) ∧
        (IsEnd Q (A.f 0) ∨ IsEnd Q (A.f 2) ∨ ThroughHole g A Q) :=
    ⟨0,by decide,P,.start,base,fun _ x => x,ok⟩
  by_cases a0 : IsEnd P (A.f 0)
  · exact stay (.inl a0)
  by_cases a2 : IsEnd P (A.f 2)
  · exact stay (.inr (.inl a2))
  by_cases a4 : IsEnd P (A.f 4)
  · obtain ⟨Q,y,m,tip,bal,carry,result⟩ := gap_tip_turn g A nd lg present hole a0 a2 a4
    have perm := reach_perm m.reach
    have localB (i) := outside_turn (v:=B.f i) perm nd bal (disjoint i 3) (disjoint i 4)
      (result.elim (fun t => t ▸ disjoint i 2) (fun t => t.1 ▸ distant i))
    have full : ThroughMate g B Q := ⟨fun i nq => base.1 i ((localB i).2.mpr nq),
      (fun i => ((localB i).1 _).symm.trans (base.2.1 i)),
      (fun i => ((localB i).1 _).symm.trans (base.2.2 i))⟩
    refine ⟨1,by decide,Q,m,full,carry,.inr ?_⟩
    rcases result with rfl|⟨_,out⟩
    · exact .inl tip
    · exact .inr (gap_normal g A (perm.nodup_iff.mpr nd) (reach_path g.symm lg m.reach)
        (fun i ne => perm.mem_iff.mpr (present i ne)) (fun u => hole (perm.mem_iff.mp u))
        (out 0) (out 2) (fun u => off (carry _ u)) (out 4))
  · exact stay (.inr (.inr (gap_normal g A nd lg present hole a0 a2 off a4)))

end CubicTrap.PentagonFactor
#print axioms CubicTrap.PentagonFactor.joint_gap_finish
