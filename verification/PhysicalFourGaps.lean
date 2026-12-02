import FourDetourColours

namespace CubicTrap.HaarPentagon
open PentagonFactor
variable {p : Nat} [Fact p.Prime]

set_option maxHeartbeats 1800000 in
/-- Four steps between successive sites of the marked hexagon use the same
exterior matching colour at the two ends. This colour occurs on no ring side. -/
theorem four_gap_colours_26 (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (bi : Function.Injective b)
    (c : Fin 6 → Fin 5) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (v : Fin 26 → Block p) (vi : Function.Injective v)
    (d : Fin 26 → Fin 5) (steps : ∀j,cross r (v j) (d j)=v (j+1))
    (t : Fin 26) (i j : Fin 6) (start : v t=b i) (stop : v (t+4)=b j)
    (off1 : v (t+1)∉Set.range b) (off2 : v (t+2)∉Set.range b) (off3 : v (t+3)∉Set.range b) :
    d t=d (t+3) ∧ ∀k,d t≠c k := by
  let G := (frame r).quotientGraph
  have step (n : Fin 26) : G.Adj (v n) (v (n+1)) := ⟨(v n,d n),rfl,steps n⟩
  have vs (n : Fin 26) : (v (n+1)).1= !(v n).1 := by rw [←steps];rfl
  have bs (n : Fin 6) : (b (n+1)).1= !(b n).1 := by rw [←ring];rfl
  have vs4 : (v (t+4)).1=(v t).1 := by
    rw [show t+4=t+1+1+1+1 by simp only [add_assoc]; rfl]
    rw [vs,vs,vs,vs,Bool.not_not,Bool.not_not]
  have shore : (b j).1=(b i).1 := stop ▸ start ▸ vs4
  have diff : i≠j := by
    intro eqv
    exact (by decide : ∀k : Fin 26,k≠k+4) t (vi (start.trans (eqv ▸ stop.symm)))
  have near : j=i+2 ∨ j=i-2 := by
    have s3 : (b (i+3)).1= !(b i).1 := by
      rw [show i+3=i+1+1+1 by simp only [add_assoc]; rfl]
      rw [bs,bs,bs,Bool.not_not]
    have s5 : (b (i+5)).1= !(b i).1 := by
      rw [show i+5=i+1+1+1+1+1 by simp only [add_assoc]; rfl]
      rw [bs,bs,bs,bs,bs,Bool.not_not,Bool.not_not]
    have ne : (!(b i).1)≠(b i).1 := by cases (b i).1 <;> decide
    have pos := (by decide : ∀ i j : Fin 6,i≠j → j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i-2 ∨ j=i+5) i j diff
    rcases pos with h|h|h|h|h
    · exact False.elim (ne ((bs i).symm.trans (h ▸ shore)))
    · exact .inl h
    · exact False.elim (ne (s3.symm.trans (h ▸ shore)))
    · exact .inr h
    · exact False.elim (ne (s5.symm.trans (h ▸ shore)))
  let x := v (t+1)
  let y := v (t+2)
  let z := v (t+3)
  have trip : x≠y ∧ x≠z ∧ y≠z := by
    have h := (by decide : ∀n : Fin 26,n+1≠n+2 ∧ n+1≠n+3 ∧ n+2≠n+3) t
    exact ⟨fun e=>h.1 (vi e),fun e=>h.2.1 (vi e),fun e=>h.2.2 (vi e)⟩
  have one : G.Adj (b i) x := start ▸ step t
  have two : G.Adj x y := by simpa only [x,y,add_assoc] using step (t+1)
  have three : G.Adj y z := by simpa only [y,z,add_assoc] using step (t+2)
  have four : G.Adj z (b j) := stop ▸ (show G.Adj z (v (t+4)) by simpa only [z,add_assoc] using step (t+3))
  have outside (k : Fin 6) : b k≠x ∧ b k≠y ∧ b k≠z :=
    ⟨fun e=>off1 ⟨k,e⟩,fun e=>off2 ⟨k,e⟩,fun e=>off3 ⟨k,e⟩⟩
  have colours : ∃a : Fin 5,(∀k,a≠c k) ∧ cross r (b i) a=x ∧ cross r z a=b j := by
    rcases near with h|h
    · let u (n : Fin 6) := b (i+n)
      let k (n : Fin 6) := c (i+n)
      have ui : Function.Injective u := fun _ _ eqv=>add_left_cancel (bi eqv)
      have ur (n : Fin 6) : cross r (u n) (k n)=u (n+1) := by simpa only [u,k,add_assoc] using ring (i+n)
      obtain ⟨a,missing,left,_,_,right⟩ := four_edge_detour_colours r ord exc u ui k ur x y z (fun n=>outside (i+n)) trip (by simpa [u] using one) two three (by simpa [u,h] using four)
      exact ⟨a,fun n=>by simpa [k] using missing (n-i),by simpa [u] using left,by simpa [u,h] using right⟩
    · let u (n : Fin 6) := b (j+n)
      let k (n : Fin 6) := c (j+n)
      have ji : i=j+2 := by rw [h];simp
      have ui : Function.Injective u := fun _ _ eqv=>add_left_cancel (bi eqv)
      have ur (n : Fin 6) : cross r (u n) (k n)=u (n+1) := by simpa only [u,k,add_assoc] using ring (j+n)
      obtain ⟨a,missing,left,_,_,right⟩ := four_edge_detour_colours r ord exc u ui k ur z y x
        (fun n=>⟨(outside _).2.2,(outside _).2.1,(outside _).1⟩)
        ⟨trip.2.2.symm,trip.2.1.symm,trip.1.symm⟩ (by simpa [u] using four.symm) three.symm two.symm (by simpa only [u,ji] using one.symm)
      have ar : cross r x a=b i := by simpa only [u,←ji] using right
      have al : cross r (b j) a=z := by simpa [u] using left
      exact ⟨a,fun n=>by simpa [k] using missing (n-j),by rw [←ar,cross_invol],by rw [←al,cross_invol]⟩
  obtain ⟨a,never,left,right⟩ := colours
  have ci (s : Block p) {u w : Fin 5} (h : cross r s u=cross r s w) : u=w :=
    congrArg Prod.snd (simple_ports r ord (s,u) (s,w) rfl h)
  have ll := ci (v t) ((steps t).trans (start ▸ left.symm))
  have rr : cross r z (d (t+3))=b j := by rw [←stop]; simpa only [z,add_assoc] using steps (t+3)
  exact ⟨ll.trans (ci z (right.trans rr.symm)),ll.symm ▸ never⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.four_gap_colours_26
