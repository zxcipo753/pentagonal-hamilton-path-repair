import ProtectedDrop
import FinalShield
namespace CubicTrap.HaarPentagon
open Posa PosaExchange SharpRepair Alternating RootMoves PentagonFactor
variable {p : ℕ}

/-- The near endpoint has arrived at the outside pivot, but the target match
is directed the wrong way. A chord from the opposite tip to the part before
the outside pivot reverses the target's direction while keeping the near
endpoint fixed. The stated inequality protects the specified matching edge. -/
theorem turn_wrong_order (r : ZMod p) {P : List (Vertex p)} {b a z w x : Vertex p}
    (head : P.head?=some z) (last : P.getLast?=some w)
    (near : z=up (mate r b) ∨ z=down (mate r b))
    (chord : (graph r).Adj w x)
    (order : ∃ L M T, P=L++x::(M++mate r b::b::T))
    (shield : ¬Uses P a (mate r a)) (safe : s(a,mate r a)≠s(x,w)) :
    ∃Q, Q∈rightMoves (adj r) P ∧ Q.head?=some z ∧
      ¬Uses Q a (mate r a) ∧ OrientedFarGate r b Q.reverse := by
  obtain ⟨L,M,T,shape⟩ := order
  let S := M++mate r b::b::T
  let Q := L++x::S.reverse
  have nonempty : S≠[] := by simp [S]
  obtain ⟨y,U,split⟩ := List.exists_cons_of_ne_nil nonempty
  have pv : Pivot (adj r) P w x y Q := by
    refine ⟨last,chord,L,U,?_,?_⟩
    · change P=L++x::(y::U)
      rw [←split]
      exact shape
    · simp [Q,split]
  have hd : Q.head?=some z := (right_change pv.move).1.symm.trans head
  refine ⟨Q,pv.move,hd,pv.keeps_absent shield safe,z,M,T++x::L.reverse,by simpa using hd,?_,near⟩
  simp [Q,S,List.reverse_append,List.append_assoc]

/-- The wrong-order arrival described above gives a protected two-turn
deletion, followed by at most one further turn to the hole's mate. -/
theorem wrong_order_repair (r : ZMod p) (h : Vertex p) {f g : Fin 5}
    (far : FarPair h.2 f g) {P : List (Vertex p)} (nd : P.Nodup) (lg : P.Chain' (graph r).Adj)
    (sup : ∀v,v∈P ↔ v≠h) {z w x : Vertex p}
    (head : P.head?=some z) (last : P.getLast?=some w)
    (near : z=up (mate r (partnerPort r h g)) ∨ z=down (mate r (partnerPort r h g)))
    (chord : (graph r).Adj w x)
    (order : ∃ L M T, P=L++x::(M++mate r (partnerPort r h g)::partnerPort r h g::T))
    (shield : ¬Uses P (partnerPort r h f) (mate r (partnerPort r h f)))
    (safe : s(partnerPort r h f,mate r (partnerPort r h f))≠s(x,w)) :
    ∃Q T, Q∈rightMoves (adj r) P ∧ Q.head?=some z ∧
      ¬Uses Q (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      Rotations (adj r) 1 Q T ∧ ¬Uses T (partnerPort r h g) (mate r (partnerPort r h g)) ∧
      ¬Uses T (partnerPort r h f) (mate r (partnerPort r h f)) ∧
      ∃n≤1, ∃S, Rotations (adj r) n T S ∧ IsEnd S (mate r h) ∧
        ¬Uses S (partnerPort r h f) (mate r (partnerPort r h f)) ∧
        ¬Uses S (partnerPort r h g) (mate r (partnerPort r h g)) := by
  obtain ⟨Q,step,tip,guard,gate⟩ := turn_wrong_order r head last near chord order shield safe
  have reach : Reach (adj r) P Q := .right .start step
  have perm := reach_perm reach
  obtain ⟨T,turn,kept,removed,finish⟩ := shielded_gate_repair r h far (perm.nodup_iff.mpr nd)
    (reach_path (frame r).symm lg reach) (fun v => perm.mem_iff.trans (sup v))
    guard (.inl (.inr gate))
  exact ⟨Q,T,step,tip,guard,turn,removed,kept,finish⟩
end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.turn_wrong_order
#print axioms CubicTrap.HaarPentagon.wrong_order_repair
