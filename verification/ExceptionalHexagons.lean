import HaarFamily

namespace CubicTrap.HaarPentagon.ExceptionalHexagons

private def vertices (p : Nat) (xs : Fin 6 → Nat) (i : Fin 6) : Block p :=
  (decide (i.val % 2 = 1), xs i)

def Witness {p : Nat} (r : ZMod p) (c : Fin 6 → Fin 5) (v : Fin 6 → Block p) : Prop :=
  Function.Injective v ∧ (∀i,cross r (v i) (c i)=v (i+1)) ∧
  (∀i,c i≠c (i+1)) ∧ c 0∉[c 1,c 3,c 5]

private instance {p : Nat} (r : ZMod p) (c : Fin 6 → Fin 5) (v : Fin 6 → Block p) :
    Decidable (Witness r c v) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def row (p : Nat) (xs : Fin 6 → Nat) (w : Fin 6 → Fin 5) : Prop :=
  ∀r : ZMod p, r^5=1 → r≠1 →
    ∃k : Fin 5, Witness r (fun i=>k*w i) (vertices p xs)

private instance (p : Nat) [NeZero p] (xs : Fin 6 → Nat) (w : Fin 6 → Fin 5) :
    Decidable (row p xs w) :=
  inferInstanceAs (Decidable (∀r : ZMod p, r^5=1 → r≠1 → ∃k : Fin 5,Witness r (fun i=>k*w i) (vertices p xs)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem rows :
    row 11 ![0,1,9,10,7,5] ![0,1,0,1,2,3] ∧
    row 31 ![0,1,30,0,29,2] ![0,1,0,1,2,1] ∧
    row 41 ![0,1,32,33,15,16] ![0,1,0,2,0,3] ∧
    row 61 ![0,1,53,54,57,58] ![0,1,0,3,0,3] := by decide +kernel

private def Representative (p : Nat) (r : ZMod p) (xs : Fin 6 → Nat) (w : Fin 6 → Fin 5) : Prop :=
  r^5=1 ∧ r≠1 ∧ Witness r w (vertices p xs)
private instance (p : Nat) (r : ZMod p) (xs : Fin 6 → Nat) (w : Fin 6 → Fin 5) :
    Decidable (Representative p r xs w) := inferInstanceAs (Decidable (_ ∧ _))

theorem printed_rows :
    Representative 11 3 ![0,1,9,10,7,5] ![0,1,0,1,2,3] ∧
    Representative 31 2 ![0,1,30,0,29,2] ![0,1,0,1,2,1] ∧
    Representative 41 10 ![0,1,32,33,15,16] ![0,1,0,2,0,3] ∧
    Representative 61 9 ![0,1,53,54,57,58] ![0,1,0,3,0,3] := by decide +kernel

/-- At every exceptional prime, and for every multiplier of order five,
a simple cyclically nonbacktracking hexagon omits its first colour
from the odd positions. -/
theorem exceptional_hexagon (p : Nat) (hp : p=11 ∨ p=31 ∨ p=41 ∨ p=61)
    (r : ZMod p) (ord : orderOf r=5) :
    ∃(c : Fin 6 → Fin 5) (v : Fin 6 → Block p), Witness r c v := by
  have power : r^5=1 := ord ▸ pow_orderOf_eq_one r
  have nontriv : r≠1 := by rintro rfl; simp at ord
  have fromRow {xs w} (rw : row p xs w) : ∃c v, Witness r c v := by
    obtain ⟨k,ok⟩ := rw r power nontriv
    exact ⟨_,_,ok⟩
  rcases hp with rfl|rfl|rfl|rfl
  · exact fromRow rows.1
  · exact fromRow rows.2.1
  · exact fromRow rows.2.2.1
  · exact fromRow rows.2.2.2

end CubicTrap.HaarPentagon.ExceptionalHexagons
#print axioms CubicTrap.HaarPentagon.ExceptionalHexagons.exceptional_hexagon
