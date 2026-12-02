import Physical25
import CorridorExpansion
import PhysicalChords

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.TileCertificate Posa PosaExchange Alternating SharpRepair PentEscape
open private CubicTrap.PentagonFactor.shield_lift_missing from SquareRouteDisagreement
open private CubicTrap.PentagonFactor.rim_blocks from PentFourLocal
variable {p : ℕ} {r : ZMod p} {H D : Rim (adj r) (mate r)} {i : Fin 5}
  {R : List (Vertex p)}

/-- Terminal flags of the finite computation lift to a fresh neighbour
of the physical endpoint. At an ordinary mark the endpoint uses the
private spoke; at the shield it exposes the missing vertex. -/
theorem checked_terminal_growth (M : Physical25 r H D i R) (norm : Fin 5 ≃ Fin 5) (l : Layout)
    (far : i=2 ∨ i=3) (origin : norm (H.f 0).2=0)
    (ring : ∀j,norm (M.c j)=colour j)
    (actual : ∀k,∃t,M.v t=M.b (l.visit k) ∧ norm (M.d (t-1))=l.ingress k ∧ norm (M.d t)=l.egress k)
    (hole : mate r (H.f 0)∉D.f 4::R) (mark : mate r (H.f i)∉D.f 4::R)
    {Q : List (Vertex p)} {z : ℕ} (run : Rooted (adj r) (List.ofFn M.Y).flatten Q)
    (tip : Q.getLast?=some (physicalSite M.b norm z)) (done1 : terminal l z=true) :
    UsableGrowth (frame r) (H.f i) (D.f 4::R) := by
  let w:=physicalSite M.b norm z
  have join : Rooted (adj r) (D.f 4::R) Q := M.run.ordinary.trans run
  have pm := reach_perm join.reach
  have mem : w∈D.f 4::R := pm.mem_iff.mp (List.mem_of_mem_getLast? (Option.mem_def.mpr tip))
  have wz : w=(M.b (decodeMark z),norm.symm (decodeColour z)) := rfl
  have notShield {a : Vertex p} (old : a≠H.f i) (used : a∈D.f 4::R) :
      s(a,mate r a)≠s(H.f i,mate r (H.f i)) := by
    intro eqv
    rcases Sym2.eq_iff.mp eqv with same|swap
    · exact old same.1
    · exact mark (swap.1 ▸ used)
  have grow (outside : mate r w∉D.f 4::R) (other : w≠H.f i) :
      UsableGrowth (frame r) (H.f i) (D.f 4::R) := by
    refine ⟨Q,w,mate r w,CubicTrap.PentagonFactor.shield_lift_missing (g:=frame r) mark join,tip,outside,?_,notShield other mem⟩
    exact ((frame r).adj _ _).mpr (.inl rfl)
  obtain ⟨_,atZero|⟨k,atK,away,s1,s2,s3,s4⟩⟩ := terminal_cases l done1
  · obtain ⟨base,zero⟩ := atZero
    have row : (H.f i).1=(H.f 0).1 := CubicTrap.PentagonFactor.rim_blocks (frame r) H i
    have ident : w=H.f 0 := by
      apply Prod.ext
      · exact (congrArg M.b base).trans (M.shield.trans row)
      · apply norm.injective
        exact (norm.apply_symm_apply _).trans (zero.trans origin.symm)
    apply grow (ident ▸ hole)
    rw [ident]
    intro eqv
    have clash := H.f.injective eqv
    rcases far with rfl|rfl
    · exact (by decide : (0:Fin 5)≠2) clash
    · exact (by decide : (0:Fin 5)≠3) clash
  · obtain ⟨t,loc,cin,cout⟩ := actual k
    let c:=norm.symm (decodeColour z)
    have cform : norm c=decodeColour z := norm.apply_symm_apply _
    have offtail := M.privatePort t (l.visit k) loc away c
      (fun h=>s3 (cform.symm.trans ((congrArg norm h).trans cin)))
      (fun h=>s4 (cform.symm.trans ((congrArg norm h).trans cout)))
      (fun h=>s1 (cform.symm.trans ((congrArg norm h).trans (ring _))))
      (fun h=>s2 (cform.symm.trans ((congrArg norm h).trans (ring _))))
    apply grow
    · simpa only [wz,atK,c] using offtail
    · intro eqv
      have block := congrArg (fun u : Vertex p=>u.1) eqv
      change M.b (decodeMark z)=(H.f i).1 at block
      exact away (M.binj (atK ▸ block.trans M.shield.symm))

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.checked_terminal_growth
