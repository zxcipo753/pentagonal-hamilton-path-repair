import FourDetourColours
import RimColourChart

namespace CubicTrap.HaarPentagon
open PentagonFactor
variable {p : Nat} [Fact p.Prime]

/-- At the middle of a pair of four-step sectors, the two distinct,
adjacent exterior ports miss all hexagon colours. Together with the
side ports of the shield, this determines the whole ring palette. -/
theorem normalized_hexagon_palette (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (bi : Function.Injective b)
    (c : Fin 6 → Fin 5) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (l : Fin 5 ≃ Fin 5) (near : ∀a b,nextColour (l a) (l b) ↔ nextColour a b)
    (sides : (l (c 0)=4 ∧ l (c 5)=1) ∨ (l (c 0)=1 ∧ l (c 5)=4))
    (x y : Fin 5) (adjacent : nextColour x y) (missX : ∀k,x≠c k) (missY : ∀k,y≠c k) :
    (fun j=>l (c j))=(![4,0,1,4,0,1] : Fin 6 → Fin 5) ∨
      (fun j=>l (c (-j-1)))=(![4,0,1,4,0,1] : Fin 6 → Fin 5) := by
  have arc (j) : (frame r).quotientGraph.Adj (b j) (b (j+1)) := ⟨(b j,c j),rfl,ring j⟩
  have ci (a : Block p) {u v : Fin 5} (h : cross r a u=cross r a v) : u=v :=
    congrArg Prod.snd (simple_ports r ord (a,u) (a,v) rfl h)
  have per (j : Fin 6) : c j=c (j+3) := by
    obtain ⟨z,entry,exit⟩ := opposite_hexagon_colours r ord exc b bi arc j
    exact (ci _ ((ring _).trans entry.symm)).trans (ci _ (exit.trans (by simpa only [add_assoc] using (ring (j+3)).symm)))
  have apart (j : Fin 6) : c j≠c (j+1) := by
    intro same
    have back : cross r (b (j+1)) (c j)=b j := by rw [←ring j,cross_invol]
    exact (by decide : ∀j : Fin 6,j≠j+1+1) j (bi ((same ▸ back).symm.trans (ring (j+1))))
  let f (j : Fin 6) := l (c j)
  have gap (j) : f j≠f (j+1) := fun eqv=>apart _ (l.injective eqv)
  have row (j) : f j=f (j+3) := congrArg l (per j)
  have table : ∀a k d u v : Fin 5, ((a=4 ∧ d=1) ∨ (a=1 ∧ d=4)) →
      a≠k → k≠d → nextColour u v → u≠a → u≠k → u≠d → v≠a → v≠k → v≠d → k=0 := by
    intro a k d u v sides ak kd huv ua uk ud va vk vd
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases huv with cc|cc <;> omega
  have hx (j) : l x≠f j := fun eqv=>missX j (l.injective eqv)
  have hy (j) : l y≠f j := fun eqv=>missY j (l.injective eqv)
  have two : f 2=f 5 := row 2
  change (f 0=4 ∧ f 5=1) ∨ (f 0=1 ∧ f 5=4) at sides
  have mid : f 1=0 := table _ _ _ _ _ (two.symm ▸ sides) (gap 0) (gap 1)
    ((near x y).mpr adjacent) (hx 0) (hx 1) (hx 2) (hy 0) (hy 1) (hy 2)
  have zero : f 0=f 3 := row 0
  have one : f 1=f 4 := row 1
  rcases sides with ⟨left,right⟩|⟨left,right⟩
  · left
    change f=_
    funext j
    fin_cases j <;> first | exact left | exact mid | exact right | exact two.trans right | exact zero.symm.trans left | exact one.symm.trans mid
  · right
    change (fun j=>f (-j-1))=_
    funext j
    fin_cases j <;> first | exact left | exact mid | exact right | exact two.trans right | exact zero.symm.trans left | exact one.symm.trans mid

omit [Fact p.Prime] in
/-- Reflection of the ring coordinates fixes the shield block and
preserves each physical sector edge. -/
theorem reverse_ring_colours (r : ZMod p) (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (ring : ∀j,cross r (b j) (c j)=b (j+1)) :
    ∀j,cross r (b (-j)) (c (-j-1))=b (-(j+1)) := by
  intro j
  have a : -j-1+1= -j := by simp
  have e := ring (-j-1)
  rw [a] at e
  rw [←e,cross_invol]
  congr 1
  ring

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.normalized_hexagon_palette
