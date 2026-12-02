import GateRepair
import OriginalDrops
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves
open private gate_turn far_after_turn from GateRepair
variable {p : ℕ}

/-- A single endpoint rotation that drops the prescribed matching edge. -/
def RightDrop (r : ZMod p) (b : Vertex p) (P : List (Vertex p)) : Prop :=
  ∃ Q, Q∈rightMoves (adj r) P ∧ ¬Uses Q b (mate r b)

def CanDrop (r : ZMod p) (b : Vertex p) (P : List (Vertex p)) : Prop :=
  RightDrop r b P ∨ RightDrop r b P.reverse

private theorem right_of_pivot {r : ZMod p} {P Q : List (Vertex p)} {b z : Vertex p}
    (pv : Pivot (adj r) P z (mate r b) b Q) (ne : z≠b) : OrientedFarGate r b P := by
  have allowed := (moves r (mate r b) z).mp ((frame r).symm _ _ pv.2.1)
  have rims := allowed.resolve_left (fun eqv => ne (eqv.trans ((frame r).invol b)))
  obtain ⟨last,_,l,t,ord,_⟩ := pv
  exact ⟨z,l,t,last,ord,rims⟩

private theorem unrestricted_right {r : ZMod p} {P : List (Vertex p)} {b : Vertex p} (nd : P.Nodup)
    (used : Uses P b (mate r b)) :
    RightDrop r b P ↔ OrientedFarGate r b P ∨ OrientedFarGate r (mate r b) P := by
  have inv : mate r (mate r b)=b := (frame r).invol _
  constructor
  · rintro ⟨Q,mv,miss⟩
    rcases (right_deletes_iff nd used).mp ⟨mv,miss⟩ with ⟨z,pv,ne⟩|⟨z,pv,ne⟩
    · exact .inr (right_of_pivot (b:=mate r b) (by rw [inv]; exact pv) ne)
    · exact .inl (right_of_pivot pv ne)
  · rintro (gate|gate)
    · obtain ⟨Q,turn,miss,_⟩ := gate_turn nd gate
      exact ⟨Q,turn,miss⟩
    · obtain ⟨Q,turn,miss,_⟩ := gate_turn nd gate
      rw [inv] at miss
      exact ⟨Q,turn,fun yes => miss (uses_symm yes)⟩

/-- With only a local matching prohibition or no palette restriction at all,
both orientations of the target may occur. These four port tests, together
with their order conditions, describe exactly when it can be dropped. -/
theorem unrestricted_drop_iff {r : ZMod p} {P : List (Vertex p)} {b : Vertex p} (nd : P.Nodup)
    (used : Uses P b (mate r b)) :
    CanDrop r b P ↔ FarGate r b P ∨ FarGate r (mate r b) P := by
  have ru := unrestricted_right (r:=r) (P:=P.reverse) (List.nodup_reverse.mpr nd)
    (b:=b) (by simpa only [Uses,reverse_edges] using used)
  rw [CanDrop,unrestricted_right nd used,ru,FarGate,FarGate]
  tauto

private theorem clean_right (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    RightDrop r (partnerPort r h g) P ↔ OrientedFarGate r (partnerPort r h g) P := by
  constructor
  · rintro ⟨Q,turn,gone⟩
    obtain ⟨z,pv,rims⟩ := (right_far_deletion_iff r h f g far nd lg sup absent used).mp ⟨turn,gone⟩
    obtain ⟨last,_,l,t,ord,_⟩ := pv
    exact ⟨z,l,t,last,ord,rims⟩
  · intro gate
    obtain ⟨Q,turn,miss,_⟩ := gate_turn nd gate
    exact ⟨Q,turn,miss⟩

/-- With the other far matching colour globally absent, only the two rim
neighbours of the outside pivot remain as possible moving ends. This
input-only test is exact for either choice of fixed end. -/
theorem clean_drop_iff_gate (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (absent : ∀v : Vertex p,v.2=f → ¬Uses P v (mate r v))
    (used : Uses P (partnerPort r h g) (mate r (partnerPort r h g))) :
    CanDrop r (partnerPort r h g) P ↔ FarGate r (partnerPort r h g) P := by
  have revleg : P.reverse.Chain' (graph r).Adj := List.chain'_reverse.mpr (lg.imp fun _ _ ed => ed.symm)
  have rhs := clean_right r h far (P:=P.reverse) (List.nodup_reverse.mpr nd) revleg
    (fun v => List.mem_reverse.trans (sup v))
    (fun v vf => by simpa only [Uses,reverse_edges] using absent v vf)
    (by simpa only [Uses,reverse_edges] using used)
  exact or_congr (clean_right r h far nd lg sup absent used) rhs

/-- If just the local far edge of colour f is absent, either orientation of
the four-port test at the other edge still gives a rotation-only completion.
The first rotation keeps the protected edge absent, even if the path uses
other matching edges of its colour. -/
theorem local_gate_repair (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h)
    (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (gate : FarGate r (partnerPort r h g) P ∨ FarGate r (mate r (partnerPort r h g)) P) :
    ∃Q, Rotations (adj r) 1 P Q ∧ ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g)) ∧
      ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      ∃ n≤1, ∃S, Rotations (adj r) n Q S ∧ IsEnd S (mate r h) := by
  rcases gate with inside|outside
  · exact far_gate_repair r h far nd lg sup shield inside
  · obtain ⟨Q,turn,gone,keep⟩ := far_gate_turn nd outside
    rw [show mate r (mate r (partnerPort r h g))=partnerPort r h g from (frame r).invol _] at gone
    have nog : ¬Uses Q (partnerPort r h g) (mate r (partnerPort r h g)) := fun yes => gone (uses_symm yes)
    have nof := keep _ shield
    have perm := reach_perm turn.reach
    exact ⟨Q,turn,nog,nof,far_after_turn r h far (perm.nodup_iff.mpr nd)
      (reach_path (frame r).symm lg turn.reach) (fun v => perm.mem_iff.trans (sup v)) nof nog⟩

/-- At an arbitrary rotation-reachable ordering the local test supplies an
actual spanning path by rotation and extension. -/
theorem reachable_gate_hamilton (r : ZMod p) (h : Vertex p) {f g : Fin 5} (far : FarPair h.2 f g)
    {P A : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) (pre : Reach (adj r) P A)
    (shield : ¬Uses A (partnerPort r h f) (mate r (partnerPort r h f)))
    (gate : FarGate r (partnerPort r h g) A ∨ FarGate r (mate r (partnerPort r h g)) A) :
    HoleSubdivision.HoleGraph.HamiltonRepair (graph r) h P := by
  have perm := reach_perm pre
  obtain ⟨Q,turn,_,_,n,_,S,extra,hit⟩ := local_gate_repair r h far (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm lg pre) (fun v => perm.mem_iff.trans (sup v)) shield gate
  exact HoleSubdivision.HoleGraph.exposure_hamilton (graph r) h (e:=adj r) (fun _ _ => Iff.rfl)
    nd lg sup ⟨S,mate r h,tailReach pre (turn.trans extra).reach,hit,((moves r h _).mpr (.inl rfl)).symm⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.unrestricted_drop_iff
#print axioms CubicTrap.HaarPentagon.clean_drop_iff_gate
#print axioms CubicTrap.HaarPentagon.local_gate_repair
#print axioms CubicTrap.HaarPentagon.reachable_gate_hamilton
