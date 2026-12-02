import PentEscape
import PentagonRigidity

namespace CubicTrap.PentEscape
open Alternating PentagonFactor

variable {α ι : Type} {e : α → α → Bool}

private def listing (g : Frame α ι e) (z : α) (i : Fin 5) : α :=
  g.coord.symm ((g.coord z).1,(g.coord z).2 + i)

def frameRim (g : Frame α ι e) (z : α) : Rim e g.mate where
  f := ⟨listing g z, fun _ _ h =>
    add_left_cancel (congrArg Prod.snd (g.coord.symm.injective h))⟩
  external := by
    intro i j eq
    change g.mate (listing g z i) = listing g z j at eq
    have h := g.outside (listing g z i)
    rw [eq] at h
    simp [listing] at h
  adj := by
    intro i x
    change e (listing g z i) x = true ↔ _
    rw [g.adj]
    have get (k : Fin 5) : g.coord (listing g z k) = ((g.coord z).1,(g.coord z).2+k) := by
      simp [listing]
    change _ ↔ x = listing g z (i-1) ∨ x = listing g z (i+1) ∨ x = g.mate (listing g z i)
    rw [get]
    constructor
    · rintro (he|⟨row,a|a⟩)
      · exact .inr (.inr he)
      · exact .inr (.inl (g.coord.injective (by rw [get]; exact Prod.ext row.symm (by simpa [add_assoc] using a))))
      · apply Or.inl
        apply g.coord.injective
        rw [get]
        refine Prod.ext row.symm ?_
        exact (show ∀ A B C : Fin 5, A+B = C+1 → C=A+(B-1) by decide) _ _ _ a
    · rintro (rfl|rfl|he)
      · rw [get]
        exact .inr ⟨rfl,.inr ((show ∀ A B : Fin 5, A+B=A+(B-1)+1 by decide) _ _)⟩
      · rw [get]
        exact .inr ⟨rfl,.inl (add_assoc ..).symm⟩
      · exact .inl he

private theorem mem_frameRim (g : Frame α ι e) (z x : α) :
    x ∈ Set.range (frameRim g z).f ↔ (g.coord x).1 = (g.coord z).1 := by
  constructor
  · rintro ⟨t,rfl⟩
    simp [frameRim,listing]
  · intro row
    use (g.coord x).2 - (g.coord z).2
    apply g.coord.injective
    change g.coord (listing g z _) = g.coord x
    simp only [listing,Equiv.apply_symm_apply]
    exact Prod.ext row.symm (add_sub_cancel ..)

theorem frame_escape (g : Frame α ι e) (p : List α) (z : α) (nz : p.Nodup)
    (legal : p.Chain' (fun x y => e x y = true)) (hz : p.getLast? = some z) :
    (∃ x ∉ p, e z x = true) ∨ Escape e g.mate p
      (fun x => (g.coord x).1 ≠ (g.coord z).1) := by
  have base : (frameRim g z).f 0 = z := by simp [frameRim,listing]
  have ret := escape_pentagon (frameRim g z) g.invol g.symm p nz legal (hz.trans (congrArg some base.symm))
  rcases ret with yes|⟨n,q,y,k,steps,tail,ex⟩
  · exact .inl (base ▸ yes)
  · exact .inr ⟨n,q,y,k,steps,tail,fun h => ex ((mem_frameRim g z y).mpr h)⟩

end CubicTrap.PentEscape
#print axioms CubicTrap.PentEscape.frame_escape
