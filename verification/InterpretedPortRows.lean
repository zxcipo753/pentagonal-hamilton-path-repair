import Physical25
import PortLayout
import RimColourChart
import ExtremalVisitLabels

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow PentagonFactor.TileCertificate PentEscape
variable {p : Nat} {r : ZMod p} {H D : Rim (adj r) (mate r)} {i : Fin 5} {R : List (Vertex p)}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem isometric_word : ∀f : Fin 5 → Fin 5,Function.Injective f →
    (∀x y,nextColour (f x) (f y) ↔ nextColour x y) →
    ∀a d k, f (a+k*(a-d))=f a+k*(f a-f d) := by
  unfold nextColour
  decide +kernel

/-- Reading the normalized row of a layout recovers precisely the
ordered five physical vertices, in either dihedral colour chart. -/
theorem interpreted_port_rows (M : Physical25 r H D i R) (l : Fin 5 ≃ Fin 5)
    (iso : ∀x y,nextColour (l x) (l y) ↔ nextColour x y) (t : Fin 26) (w : Fin 6 ≃ Fin 6)
    (atSite : ∀j,M.v (visitSite t j)=M.b (w j)) :
    let layout : Layout := ⟨w,fun k=>l (M.d (visitSite t k-1)),fun k=>l (M.d (visitSite t k))⟩
    let site (n : Nat) : Vertex p := (M.b (decodeMark n),l.symm (decodeColour n))
    ∀k,(rimWord layout k).map site=M.Y (visitSite t k) := by
  intro layout site k
  rw [M.spell _ ⟨_,(atSite k).symm⟩]
  simp only [rimWord,List.map_map]
  apply List.map_congr_left
  intro h _
  let u:=M.d (visitSite t k-1)
  let z:=M.d (visitSite t k)
  let n:=l u+h*(l u-l z)
  have mk : decodeMark (number (w k) n)=w k := (by decide : ∀j c,decodeMark (number j c)=j) _ _
  have coord : decodeColour (number (w k) n)=n := (by decide : ∀j c,decodeColour (number j c)=c) _ _
  change (M.b (decodeMark (number (w k) n)),l.symm (decodeColour (number (w k) n)))=_
  rw [mk,coord,atSite]
  apply congrArg (fun a : Fin 5=>(M.b (w k),a))
  change l.symm n = u+h*(u-z)
  apply l.injective
  rw [l.apply_symm_apply,isometric_word l l.injective iso]

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.interpreted_port_rows
