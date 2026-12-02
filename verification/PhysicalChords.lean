import Physical25
import PortLayout
import RimColourChart

namespace CubicTrap.HaarPentagon
open PentagonFactor PentagonFactor.TileCertificate PentEscape
variable {p : Nat}

def physicalSite (b : Fin 6 → Block p) (l : Fin 5 ≃ Fin 5) (u : Nat) : Vertex p :=
  (b (decodeMark u),l.symm (decodeColour u))

theorem shield_mate_off_ring {r : ZMod p} {H D : Rim (adj r) (mate r)} {i : Fin 5}
    {R : List (Vertex p)} (M : Physical25 r H D i R) (j : Fin 6) :
    M.b j≠(mate r (H.f i)).1 := by
  intro h
  have step := M.spine 25
  rw [M.endSite,M.shield,M.shieldOut] at step
  exact M.off 25 0 j M.endSite (step.symm.trans h.symm)

/-- Every edge used by a port script is a physical edge of the
shield-deleted graph in the unscaled Haar coordinates. -/
theorem physical_chords {r : ZMod p} (f : Vertex p) (b : Fin 6 → Block p) (c : Fin 6 → Fin 5)
    (ring : ∀j,cross r (b j) (c j)=b (j+1)) (l : Fin 5 ≃ Fin 5)
    (near : ∀x y,nextColour (l x) (l y) ↔ nextColour x y)
    (col : ∀j,l (c j)=colour j) (outside : ∀j,b j≠(mate r f).1) :
    ∀u v,chord u v=true →
      withoutEdge (adj r) f (mate r f) (physicalSite b l u) (physicalSite b l v)=true := by
  intro u v allowed
  simp only [withoutEdge,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · apply (graph_adj r _ _).mpr
    simp only [chord,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨same,sides⟩|⟨eqCol,left|right⟩
    · right
      refine ⟨congrArg b same,?_⟩
      have n : nextColour (decodeColour u) (decodeColour v) := by
        rcases sides with cw|ccw
        · exact .inr cw
        · exact .inl (by rw [ccw];simp)
      have lift := (near (l.symm (decodeColour u)) (l.symm (decodeColour v))).mp (by simpa using n)
      exact lift.symm
    · left
      rcases left with ⟨link,sameColour⟩
      have hx := l.injective (show l (l.symm (decodeColour u))=l (c (decodeMark u)) by simpa only [l.apply_symm_apply,col] using sameColour)
      apply Prod.ext
      · change b (decodeMark v)=cross r (b (decodeMark u)) (l.symm (decodeColour u))
        rw [hx,ring,link]
      · exact congrArg l.symm eqCol.symm
    · left
      rcases right with ⟨link,sameColour⟩
      have hx := l.injective (show l (l.symm (decodeColour u))=l (c (decodeMark v)) by simpa only [l.apply_symm_apply,col] using sameColour)
      apply Prod.ext
      · change b (decodeMark v)=cross r (b (decodeMark u)) (l.symm (decodeColour u))
        rw [hx,link,←ring,cross_invol]
      · exact congrArg l.symm eqCol.symm
  · intro eqv
    rcases Sym2.eq_iff.mp eqv with direct|reverse
    · exact outside _ (congrArg Prod.fst direct.2)
    · exact outside _ (congrArg Prod.fst reverse.1)

end CubicTrap.HaarPentagon
#print axioms CubicTrap.HaarPentagon.physical_chords
