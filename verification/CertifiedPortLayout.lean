import MarkedExteriorColours
import PortLayoutCover

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.CycleFlow PentagonFactor.TileCertificate
variable {p : Nat} [Fact p.Prime]

/-- The geometric palette data of the 26-cycle induce an actual accepted
layout, oriented in the same direction as the physical spine. -/
theorem certified_port_layout (r : ZMod p) (ord : orderOf r=5)
    (exc : p≠11 ∧ p≠31 ∧ p≠41 ∧ p≠61) (b : Fin 6 → Block p) (bi : Function.Injective b)
    (c : Fin 6 → Fin 5) (ring : ∀j,cross r (b j) (c j)=b (j+1))
    (v : Fin 26 → Block p) (vi : Function.Injective v)
    (d : Fin 26 → Fin 5) (steps : ∀j,cross r (v j) (d j)=v (j+1))
    (off : ∀j i k,v j=b i → v (j+1)=b k → False) (visits : ∀k,∃j,v j=b k)
    (last : v 25=b 0) (norm : Fin 5 ≃ Fin 5) (palette : ∀k,norm (c k)=colour k)
    (entryF : norm (d 24)=3) (exitF : norm (d 25)=2)
    (near : ∀n,v n∈Set.range b → norm (d n)=norm (d (n-1))+1 ∨ norm (d n)=norm (d (n-1))-1) :
    ∃ t : Fin 26, ∃w : Fin 6 ≃ Fin 6, (∀j,v (visitSite t j)=b (w j)) ∧
      let l : Layout := ⟨w,fun j=>norm (d (visitSite t j-1)),fun j=>norm (d (visitSite t j))⟩
      passes l=true ∧ ∃ev od s t₁ a b₁ c₁ d₁,encode ev od s t₁ a b₁ c₁ d₁=l := by
  obtain ⟨t,w,atSite,parity,short,long⟩ := ordered_gap_palette r ord exc b bi c ring v vi d steps off visits
  refine ⟨t,w,atSite,?_⟩
  intro l
  have legal (j : Fin 6) (n : j=2 ∨ j=5) (nxt : w (j+1)=w j+1 ∨ w (j+1)=w j-1) : l.egress j≠l.ingress (j+1) := by
    apply fun eqv=>long j n ?_ (norm.injective eqv)
    rcases nxt with f|rev
    · exact ⟨(b (w j),c (w j)),rfl,(ring _).trans (congrArg b f.symm)⟩
    · have eqv := ring (w j-1)
      rw [sub_add_cancel] at eqv
      refine ⟨(b (w j),c (w j-1)),rfl,?_⟩
      change cross r (b (w j)) (c (w j-1))=b (w (j+1))
      rw [rev,←eqv,cross_invol]
  have restrict (j : Fin 6) : l.ingress j≠colour (l.visit j) ∧ l.ingress j≠colour (l.visit j-1) ∧
      l.egress j≠colour (l.visit j) ∧ l.egress j≠colour (l.visit j-1) := by
    obtain ⟨a,z,y,x⟩ := exterior_excludes_ring_colours r b c ring v d steps off (atSite j)
    exact ⟨fun h=>a (norm.injective (h.trans (palette _).symm)),fun h=>z (norm.injective (h.trans (palette _).symm)),
      fun h=>y (norm.injective (h.trans (palette _).symm)),fun h=>x (norm.injective (h.trans (palette _).symm))⟩
  have valid : passes l=true := by
    apply List.all_eq_true.mpr
    intro j _
    have no := restrict j
    have tail : l.visit j=0 → l.ingress j=3 ∧ l.egress j=2 := by
      intro atF
      have pos : visitSite t j=25 := vi ((atSite j).trans ((congrArg b atF).trans last.symm))
      change norm (d (visitSite t j-1))=3 ∧ norm (d (visitSite t j))=2
      rw [pos]
      exact ⟨entryF,exitF⟩
    have allowed :
        (!( (j==2 || j==5) && (l.visit (j+1)==l.visit j+1 || l.visit (j+1)==l.visit j-1)) ||
          l.egress j != l.ingress (j+1))=true := by
      by_cases lg : j=2 ∨ j=5
      · by_cases neighbor : l.visit (j+1)=l.visit j+1 ∨ l.visit (j+1)=l.visit j-1
        · have diff := legal j lg neighbor
          simp [diff]
        · obtain ⟨a,b⟩ := not_or.mp neighbor
          simp [a,b]
      · obtain ⟨a,b⟩ := not_or.mp lg
        simp [a,b]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,allowed⟩
    by_cases isF : l.visit j=0
    · simp [isF,(tail isF).1,(tail isF).2]
    · simp [isF,no]
  refine ⟨valid,layout_is_encoded l w.injective parity (fun j=>near _ ⟨_,(atSite j).symm⟩)
    (fun j a z=>congrArg norm (short j a z).1) ?_⟩
  intro j a h
  have free : ∀k,l.egress j≠colour k := fun k x=>(short j a h).2 k (norm.injective (x.trans (palette k).symm))
  exact (by decide : ∀x : Fin 5,(∀k,x≠colour k) → x=2 ∨ x=3) _ free

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.certified_port_layout
