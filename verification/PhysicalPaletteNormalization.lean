import Physical25
import CertifiedPortLayout
import RankSixPalette
import RimColourChart

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow PentagonFactor.TileCertificate PentEscape
variable {p : Nat} [Fact p.Prime] {r : ZMod p} {H D : Rim (adj r) (mate r)} {i : Fin 5} {R : List (Vertex p)}

private def reversePhysical (M : Physical25 r H D i R) : Physical25 r H D i R where
  b j := M.b (-j)
  c j := M.c (-j-1)
  v := M.v
  d := M.d
  Y := M.Y
  binj := fun _ _ eqv=>neg_injective (M.binj eqv)
  vinj := M.vinj
  shield := by simpa using M.shield
  endSite := by simpa using M.endSite
  ring := reverse_ring_colours r M.b M.c M.ring
  spine := M.spine
  off := fun t j k=>M.off t (-j) (-k)
  visits := fun j=>M.visits (-j)
  sides := by rcases M.sides with a|a <;> first | exact Or.inr ⟨a.2,a.1⟩ | exact Or.inl ⟨a.2,a.1⟩
  shieldIn := M.shieldIn
  shieldOut := M.shieldOut
  near := fun t h=>M.near t (by obtain ⟨j,h⟩:=h; exact ⟨-j,h⟩)
  spell := fun t h=>M.spell t (by obtain ⟨j,h⟩:=h; exact ⟨-j,h⟩)
  run := M.run
  privatePort := by
    intro t j mark away k ingress egress side previous
    apply M.privatePort t (-j) mark (by simpa using away) k ingress egress
    · have eqv : -(j-1)-1= -j := by ring
      simpa only [eqv] using previous
    · exact side

/-- Select the orientation of the hexagon and the coordinate chart on its
five colours, while retaining the original marked tip and physical order. -/
theorem physical_palette_normalization (M : Physical25 r H D i R) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (far : i=2 ∨ i=3) :
    ∃N : Physical25 r H D i R, ∃l : Fin 5 ≃ Fin 5, (∀x y,nextColour (l x) (l y) ↔ nextColour x y) ∧
      l (H.f 0).2=0 ∧ l (N.d 24)=3 ∧ l (N.d 25)=2 ∧ (∀j, l (N.c j)=colour j) := by
  obtain ⟨l,lnear,_,hole,tip,entry,sides⟩:=rim_colour_chart r H far
  obtain ⟨t,w,sites,_,short,_⟩:=ordered_gap_palette r ord exc M.b M.binj M.c M.ring M.v M.vinj M.d M.spine M.off M.visits
  obtain ⟨x,y,adjacent,xc,yc⟩:=adjacent_outside_palette M.b M.c M.v M.d t w sites short
    (fun n mem=>(M.near n mem).symm)
  have shieldSides : (l (M.c 0)=4 ∧ l (M.c 5)=1) ∨ (l (M.c 0)=1 ∧ l (M.c 5)=4) := by
    rcases M.sides with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> rcases sides with c|c <;> tauto
  obtain left|right := normalized_hexagon_palette r ord exc M.b M.binj M.c M.ring l lnear shieldSides x y adjacent xc yc
  · exact ⟨M,l,lnear,hole,M.shieldIn ▸ entry,M.shieldOut ▸ tip,fun j=>congrFun left j⟩
  · exact ⟨reversePhysical M,l,lnear,hole,M.shieldIn ▸ entry,M.shieldOut ▸ tip,fun j=>congrFun right j⟩

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.physical_palette_normalization
